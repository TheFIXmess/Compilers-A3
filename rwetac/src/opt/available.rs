//! Analysis of available expressions: already computed expressions and valid at each point, whose variables haven't changed since.
//!
//! A fact: expression + variable that holds its value.
//! Merge rule (must): A fact counts only if it is valid at every path. At a merge is kept only what's in all of them (intersection).
//! Direction (forward): Information flows from start of the program downward.
use std::collections::{HashMap, HashSet};
use std::fmt;

use crate::opt::{cfg::Cfg, liveness, solver::{Analysis, Direction}};
use crate::wtac::wtac_ast::{self as W, Instruction, Value};

/// Calculation of what's to the right of '=', without where the result goes, so that 2 lines doing the same calculation give equal Exprs.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Expr {
    Binary {
        op: W::BinaryOp, left: Value, right: Value, t: W::WType 
    },
    Unary {
        op: W::UnaryOp, src: Value, t: W::WType
    },
}

/// Only variables and constants count. A Mem operand is a memory load, which we leave out.
fn is_simple(v: &Value) -> bool {
    matches!(v, Value::Var(_) | Value::Imm(..))
}

/// `a op b == b op a`, so we can put the operands in a fixed order.
fn is_commutative(op: &W::BinaryOp) -> bool {
    matches!(op, W::BinaryOp::Add | W::BinaryOp::Mult | W::BinaryOp::Or | W::BinaryOp::And | W::BinaryOp::Eq | W::BinaryOp::Neq )
}

/// The expression `instr` computes, if it is one we track.
pub fn expr_of_instr(instr: &Instruction) -> Option<Expr> {
    match instr {
        Instruction::Binary { op, src1, src2, t, .. } => {
            if !is_simple(src1) || !is_simple(src2) {
                return None;
            }
            let mut left = src1.clone();
            let mut right = src2.clone();
            // b + a becomes a + b: same key for both orders
            if is_commutative(op) && format!("{:?}", left) > format!("{:?}", right) {
                std::mem::swap(&mut left, &mut right);
            }
            Some(Expr::Binary { op: op.clone(), left, right, t: t.clone() })
        }
        Instruction::Unary { op, src, t, .. } => { 
            if !is_simple(src) {
                return None;
            }
            let a = src.clone();
            Some(Expr::Unary { op: op.clone(), src: a, t: t.clone() })
        }
        _ => None,
    }
}

impl Expr {
    /// Checks if the calculation uses 'var'. The result is used to kill the facts that use 'var' when it changes.
    pub fn reads(&self, var: &str) -> bool {
        let is_var = |v: &Value| matches!(v, Value::Var(name) if name == var);
        match self {
            Expr::Binary { left, right, .. } => is_var(left) || is_var(right),
            Expr::Unary { src, .. } => is_var(src)
        }
    }
}

/// Teaches Rust how to turn Expr into text. --facts available shows a.0 + b.1 instead of a long Binary { op: Add, ... }.
impl fmt::Display for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Expr::Binary { op, left, right, .. } => write!(f, "{} {} {}", left, op, right),
            Expr::Unary { op, src, .. } => write!(f, "{} {}", op, src),
        }
    }
}

/// The pair (expression, holder) that `instr` makes available, if any.
fn gen_of(instr: &Instruction) -> Option<(Expr, String)> {
    let expr = expr_of_instr(instr)?;
    // The variable of the left of '=', where the result is stored.
    let holder = match instr {
        Instruction::Binary { dst: Value::Var(d), .. }
        | Instruction::Unary { dst: Value::Var(d), .. } => d.clone(), 
        _ => return None,
    };
    // a = a + 1: the line changes its own input, so nothing stays available.
    if expr.reads(&holder) {
        return None;
    }
    Some((expr, holder))
}

/// Forward must analysis: which (expression, holder) pairs are available at each point.
#[derive(Debug,Clone)]
pub struct AvailableExprAnalysis {
    /// A call may change any of these so it kills expressions that use them.
    globals: HashSet<String>,
    /// Every pair in the function: the 'top' where the must analysis starts.
    all: HashSet<(Expr, String)>,
}

impl AvailableExprAnalysis {
    /// Prepares the analysis for one function: remembers the globals and collects every (expression, holder) pair, which is the starting point for the blocks.
    pub fn new(cfg: &Cfg) -> Self {
        let mut all = HashSet::new();
        for block in cfg.blocks.values() {
            for (_, instr) in &block.lab_instructions {
                if let Some(pair) = gen_of(instr) {
                    all.insert(pair);
                }
            }
        }
        AvailableExprAnalysis { globals: cfg.globals.keys().cloned().collect(), all }
    }
}

impl Analysis for AvailableExprAnalysis {
    /// (expression, holder): "the value of expression is in holder".
    type Fact = HashSet<(Expr, String)>;

    /// Intersection of all predecessor out-facts (must analysis).
    fn combine(&self, facts: &[&Self::Fact]) -> Self::Fact {
         let mut all_set = HashSet::new();

        // Start with the union of all facts, then keep only the pairs that are in every fact.
        for fact in facts {
            all_set.extend(fact.iter().cloned());
        }
        for fact in facts {
            all_set.retain(|x| fact.contains(x));
        }
        all_set
    }

    /// `OUT = (IN - kill) ∪ gen`
    fn flow(&self, in_fact: &Self::Fact, lab_instr: (usize, &W::Instruction)) -> Self::Fact {
        let mut out = in_fact.clone();
        let instr = lab_instr.1;
        // KILL at a call: the callee may change any global.
        if let Instruction::FCall { .. } = instr {
            out.retain(|(e, h)| !self.globals.contains(h) && !self.globals.iter().any(|g| e.reads(g)));
        }
        // KILL: the line writes `def`, so pairs that use it or are held in it are out of date.
        if let Some(def) = liveness::def_of_instr(instr) {
            out.retain(|(e, h)| *h != def && !e.reads(&def));
        }
        // GEN
        if let Some(pair) = gen_of(instr) {
            out.insert(pair);
        }
        out
    }

    fn direction() -> Direction {
        Direction::Forwards
    }

    fn initial_fact(&self) -> Self::Fact {
        HashSet::new()
    }

    /// Entry block starts empty. The rest of the blocks start with all pairs, otherwise a loop would intersect with an empty back edge and lose everything.
    fn init_facts(&self, cfg: &Cfg) -> (HashMap<usize, Self::Fact>, HashMap<usize, Self::Fact>) {
        let mut in_facts = HashMap::new();
        let mut out_facts = HashMap::new();


        for block_id in cfg.blocks.keys() {
            in_facts.insert(*block_id, self.initial_fact());
            let out = if *block_id == cfg.get_entry() { HashSet::new() } else { self.all.clone() };
            out_facts.insert(*block_id, out);
        }

        (in_facts, out_facts)
    }

    fn describe_fact(&self, fact: &Self::Fact) -> Vec<String> {
        fact.iter().map(|(e, h)| format!("{} [{}]", e, h)).collect()
    }
}
//! Analysis of available expressions: already computed expressions and valid at each point, whose variables haven't changed since.
//!
//! A fact: expression + variable that holds its value.
//! Merge rule (must): A fact counts only if it is valid at every path. At a merge is kept only what's in all of them (intersection).
//! Direction (forward): Information flows from start of the program downward.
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
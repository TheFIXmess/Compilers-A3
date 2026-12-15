//! Common subexpression elimination.
//!
//! Uses available expressions to replace a repeated computation with a copy
//! from a variable that already holds the same expression. Before:
//!     tmp.1 : i64 = a + b
//!     tmp.2 : i64 = a + b
//! After:
//!     tmp.1 : i64 = a + b
//!     tmp.2 : i64 = tmp.1

use tracing::{debug, instrument};

use crate::opt::available::{expr_of_instr, AvailableExprAnalysis};
use crate::opt::cfg::Cfg;
use crate::opt::solver::AnalysisResults;
use crate::wtac::wtac_ast::{Instruction, Value};

/// Replaces a repeated expression with a copy from an available holder.
/// Returns `true` if any instruction was rewritten.
#[instrument(skip(cfg, res), level = "Debug")]
pub fn eliminate_common_subexpressions(
    cfg: &mut Cfg,
    res: &AnalysisResults<AvailableExprAnalysis>,
) -> bool {
    let mut changed = false;

    for (block_id, block) in cfg.blocks.iter_mut() {
        for (i, instr) in block.lab_instructions.iter_mut() {
            let Some(expr) = expr_of_instr(instr) else {
                continue;
            };

            let facts = res.instr_in(*block_id, *i);
            let var = facts
                .iter()
                .filter_map(|(e, h)| if e == &expr { Some(h) } else { None })
                // Pick the smallest holder so the output is deterministic across runs.
                .min()
                .cloned();

            let Some(var) = var else {
                continue;
            };

            let (dst, t) = match instr {
                Instruction::Binary {
                    dst: Value::Var(d),
                    t,
                    ..
                }
                | Instruction::Unary {
                    dst: Value::Var(d),
                    t,
                    ..
                } => (d.clone(), t.clone()),
                _ => continue,
            };

            let old_instr = instr.clone();
            // Later lines still use dst, so we copy into it instead of deleting the line. copy and dce clean up after.
            *instr = Instruction::Copy {
                src: Value::Var(var),
                dst: Value::Var(dst),
                t,
            };

            debug!("{} -> {}", old_instr, instr);
            changed = true;
        }
    }

    changed
}

/-
FH.U_Base: two notions used in the repaired statements of both copies of the types (FHG, FH). No axioms, no `sorry`.
-/
import FH.B_Defs
noncomputable section
namespace FH
/-- the outside history can occur: every inner history from `w_lo` to `w_hi` merges with it to a history without zero matrix element. The same text as
`FH.ExtValid` of FH.DR_Stmt (that file cannot be imported next to the FHG types); the two agree by `rfl` (FH.U_FStmt). -/
def ExtV (Q : Box) (lam : Record) (ext : History) : Prop := ∀ acts : List Timed,
  (∀ a ∈ acts, Q.t0 < a.t ∧ a.t < Q.t1 ∧ ∀ u ∈ a.us, u.x ∈ Q.sites) →
  (∃ v, run (chron acts) lam.wlo = some v ∧ ∀ x ∈ Q.sites, v x = lam.whi x) → (run (chron (ext.acts ++ acts)) ext.w).isSome = true
end FH

/-
FH.P_Tie: `TieS D (modelP D pref) 0`: on every square torus of side `≥ 2` the layer of the definite model is `Ĥ, Q, S, b, π` of FH.I_Model with `W = 1`; the field `ca` holds with `C_a = 0`.
No axioms, no `sorry`.
-/
import FH.P_Model

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX
/-- links of the square torus as bonds of the shape -/
def lkB (L : ℕ) [NeZero L] (h2 : 2 ≤ L) : Link L ≃ Bd (FHG.tor L) where
  toFun e := ⟨(vE L e.1, !e.2), by rw [nb_vE h2]; rfl⟩
  invFun e := ((vE L).symm e.1.1, !e.1.2)
  left_inv e := by simp
  right_inv e := by apply Subtype.ext; simp
lemma lkB_fs (L : ℕ) [NeZero L] (h2 : 2 ≤ L) (e : Link L) : bfs (lkB L h2 e) = vE L e.fst := rfl
lemma lkB_sn (L : ℕ) [NeZero L] (h2 : 2 ≤ L) (e : Link L) : bsn (lkB L h2 e) = vE L e.snd := by
  exact Option.some_injective _ ((Option.some_get _).trans (nb_vE h2 e.1 e.2))
lemma tiltB_zero (s : FHG.Shape) : tiltB s FHG.Fld.zero = fun _ => 0 := by funext e; unfold tiltB; split_ifs <;> rfl
/-- the Hamiltonian of the shape `tor (n+1)` is `Ĥ` -/
theorem HP_tor (D : Local) (ε : ℝ) (n : ℕ) (h2 : 2 ≤ n + 1) : HP D ε (FHG.tor (n + 1)) FHG.Fld.zero = Hhat D (n + 1) ε := by
  unfold HP; rw [tiltB_zero, ← gH_reindex D (ord (FHG.tor (n + 1))) (lkB (n + 1) h2), ← gH_tor D (n + 1) ε]
  have e1 : (fun e => bfs (lkB (n + 1) h2 e)) = fun e => (e.fst : HI.Site (n + 1)) := rfl
  have e2 : (fun e => bsn (lkB (n + 1) h2 e)) = fun e => (e.snd : HI.Site (n + 1)) := by funext e; exact lkB_sn (n + 1) h2 e
  rw [e1, e2]; rfl
/-- **the field `tie`**, with `C_a = 0` -/
theorem modelP_TieS (D : Local) (pref) : TieS D (modelP D pref) 0 := by
  refine ⟨rfl, rfl, fun ε L nz h0 hev h4 => ?_⟩
  cases L with
  | zero => exact absurd rfl nz.out
  | succ n =>
    refine ⟨0, (1 : Matrix (Fock (n + 1)) (Fock (n + 1)) ℝ), by simp, ?_⟩
    have one : ∀ {X : Matrix (Fock (n + 1)) (Fock (n + 1)) ℝ} {Y : FOp (n + 1)}, cx X = Y → cxr (1 : Matrix (Fock (n + 1)) (Fock (n + 1)) ℝ) * cx X = Y * cxr (1 : Matrix (Fock (n + 1)) (Fock (n + 1)) ℝ) := fun {X Y} h => by
      rw [cxr_one, h]; exact (one_mul Y).trans (mul_one Y).symm
    refine ⟨?_, ?_, one ?_, one ?_, one ?_, fun x => one ?_, fun x => one ?_⟩
    · rw [cxr_one]; exact (congrArg (· * _) conjTranspose_one).trans (one_mul _)
    · rw [cxr_one]; exact (congrArg (_ * ·) conjTranspose_one).trans (mul_one _)
    · rw [zero_mul, Complex.ofReal_zero, zero_smul, add_zero]
      exact (cx_rpt (gH_RM ε)).trans (HP_tor D ε n (by omega))
    · exact (cx_rpt QS_RM).trans (QS_tor (n + 1))
    · exact cx_rpt (RM.dg _)
    · exact cx_rpt (bF_RM D _)
    · exact cx_rpt (qF_RM D _)
end FH.P
#print axioms FH.P.modelP_TieS

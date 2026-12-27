/-
FH.Tm7_Stages. On terminal sides one allowed lower threshold for R₀ puts all stages in the C.17 part of Dat7. This avoids any appeal to G.8.
-/
import FH.Tm7_Potential
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Tm7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ}
variable [FHGR.U.Item3] {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}

theorem stages (hf : FHGR.U.Adm3 F) (M : FHG.Model) (C₁₇ : ℝ) :
    ∃ t : FHG.Thr, ∀ q : FHG.Par, q.Ok F t → ∀ (μ u : ℝ) (j : ℕ) (y : FHG.Fld) (g : ℝ),
      0 < u → u ≤ 3*q.Df → (∀ X h mk, M.pref F q μ 0 y g X h mk = 0) →
      (∀ i < j, Real.log (2+u)^F.M₀ < FHG.Rj F q i → FHGR.C17 M F q C₁₇ μ i y g) →
      norm q.ε₀ (M.pref F q μ j y g) := by
  obtain ⟨t,p⟩ := FH.HX.U.norm_of (M:=M) hf C₁₇
  have a := hf.ok.s
  have m : 0 ≤ F.M₀ := by
    by_contra! h
    have k := mul_neg_of_neg_of_pos h a.1
    linarith [a.2.2.2.2.1]
  let r : FHG.Thr := ⟨1,fun d _ _ _ => Real.log (2+3*d)^F.M₀+1,1,one_pos⟩
  refine ⟨t.sup r,?_⟩
  intro q hq μ u j y g hu hU z h
  refine p q hq.left μ j y g z (fun i hi => h i hi ?_)
  have k : 0 < Real.log (2+u) := Real.log_pos (by linarith)
  have b : Real.log (2+u)^F.M₀ ≤ Real.log (2+3*q.Df)^F.M₀ :=
    Real.rpow_le_rpow k.le (Real.log_le_log (by linarith) (by linarith)) m
  have l : Real.log (2+3*q.Df)^F.M₀ + 1 ≤ q.R₀ := hq.right.R.2
  have n : Real.log (2+u)^F.M₀ < q.R₀ := by linarith
  exact lt_of_lt_of_le n (FHGR.Rj_ge hf.ok ((Real.rpow_nonneg k.le _).trans n.le) i)

#print axioms stages
end FH.Tm7

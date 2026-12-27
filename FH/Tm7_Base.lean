/-
FH.Tm7_Base. Apply D.4 with zero potential and zero external field at the original rate. No change of the acceptance tests.
-/
import FH.Tm7_Sum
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
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
theorem zero_ok {ε : ℝ} (h : 0 ≤ ε) (h' : ε ≤ 1) :
    FHGR.U.PotOkM ε (fun _ _ _ => 0) := by
  refine {
    reads := by intros;rfl, norm := ⟨fun _ => 0,?_,?_⟩, small := h',
    periods := by intros;rfl, rev := by intros;rfl, refl := by intros;rfl,
    nopin := by intros;rfl, meas := by intros;exact measurable_const,
    empty := by intros;rfl, conn := by intros;rfl }
  · simp
  · intro z s _
    simpa using h

theorem base (s : s₀ ≤ u) (h0 : 0 ≤ q.ε₀) (h1 : q.ε₀ ≤ 1)
    (h4 : FHGR.U.D4 F q (M:=M) s₀ μ m)
    (hg : 0 < g) (hg1 : g < 1) (hc : Q.IsCube) (hs : Q.s = u)
    (ha : FHG.Adm (FHG.prm M F q μ m) (FHGR.Hof g) Q lam)
    (he : FHGR.U.ExtOk ext Q lam) :
    E (-(F.X.C4 * u ^ (3 + 7 * F.σ))) * net g Q lam ≤
    bare (FHG.prm M F q μ m) g Q lam := by
  have hu : 0 < u := hs ▸ hc.2.2.2 ▸ Q.hlen
  have hl := Real.log_pos ((one_lt_div hg).mpr hg1)
  have hH : FHGR.Hof g = er (Real.log (1/g)) := if_neg hg.ne'
  have hp : FHGR.Hof g ≠ 0 := hH ▸ (ENNReal.ofReal_pos.mpr hl).ne'
  let P := FHG.prm M F q μ m
  have h9 : FHG.B9 P u (FHGR.Hof g) (FHGR.Hof g) := by
    refine ⟨mul_le_of_le_one_left' ?_,le_rfl⟩
    exact ENNReal.ofReal_le_one.mpr (sub_le_self _ (by positivity))
  have h10 : FHG.B10 P u (FHGR.Hof g) 0 := by
    have z : FHG.n3 0 = 0 := by simp [FHG.n3]
    unfold FHG.B10
    rw [z]
    exact le_min (by positivity) (mul_nonneg (by positivity)
      (le_trans (by positivity) (le_max_left (u ^ (-P.γ)) _)))
  have a := h4 _ (zero_ok h0 h1) u s Q _ _ 0 lam ext hc hs hp h9 h10 ha he
  have eq : gOf (er (Real.log (1/g))) = g := by
    rw [gOf,if_neg ENNReal.ofReal_ne_top,ENNReal.toReal_ofReal hl.le,
      one_div,Real.log_inv,neg_neg,Real.exp_log hg]
  have zz : FHG.PhiOnM (fun _ _ _ => 0) Q ext [] = 0 := by
    funext x
    cases ext <;> simp [FHG.PhiOnM]
  rw [hH,eq,FHG.Zo,FHG.ZoF,zz] at a
  rw [net,FHGR.erg hg]
  unfold E
  rw [← ENNReal.ofReal_mul (by positivity),← Real.exp_add]
  exact FHGR.low_er hl.le a

#print axioms base
end FH.Tm7

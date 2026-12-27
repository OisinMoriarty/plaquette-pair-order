/-
FH.Gc7_Ready. Full uniform choice of the two cutoffs and remaining budgets.
-/
import FH.Gc7_Point
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
variable {e : FHG.Flag} {U : FHG.MPot}
variable {x T J W L N I V Y b' K D : ℝ}
open FHGR.U.X

/-- All conditions on the side threshold and the outer size are uniform in the rate. -/
theorem budget (hf : F.Ok) (hC : 0 < C) (D : ℝ) (h : (1/FHG.cstar F.X.P₀)^(1/F.ξ) ≤ CK) :
    ∃ U : ℝ, ∀ Cy > 0, ∃ d₀ : ℕ, ∀ (d : ℕ), d₀ ≤ d →
    ∀ (M : FHG.Model) (q : FHG.Par) (μ m u g : ℝ) (y : FHG.Fld)
      (Q : Box) (lam : Record), U ≤ u → FHGR.G11 F d g → y.nm ≤ Cy*(d:ℝ)^(-F.γ) →
    FHG.cstar F.X.P₀ * u^F.ξ ≤ Real.log (1/g) → |(FHG.prm M F q μ m).p| ≤ D →
    Q.IsCube → Q.s = u → FHG.Adm (FHG.prm M F q μ m) (FHGR.Hof g) Q lam →
    ∃ R, Ready (FHG.prm M F q μ m) F Q lam u g C R y := by
  obtain ⟨K,hK,net⟩ := F_2_proved (Sc7.valid hf)
  obtain ⟨U,a⟩ := eventually_atTop.mp (margin hf C K hC hK)
  refine ⟨max (max U 256) (F.X.P₀.B:ℝ),?_⟩
  intro Cy hc
  obtain ⟨d₀,j⟩ := eventually_atTop.mp (tiny hf h hc (cut_pos F K D))
  refine ⟨d₀,?_⟩
  intro d hd M q μ m u g y Q lam hu hg hy l p sq side ad
  simp only [max_le_iff] at hu
  have u1 : 1 ≤ u := by linarith [hu.1.2]
  have u0 : 0 < u := by linarith
  let P := FHG.prm M F q μ m
  let L := Real.log (1/g)
  have g0 : 0 < g := (Real.exp_pos _).trans_le hg.1
  have ll : 0 < L := (mul_pos (cs F) (Real.rpow_pos_of_pos u0 _)).trans_le l
  have e : FHGR.Hof g = er L := if_neg g0.ne'
  have b : (P.B : ℝ) ≤ Q.s := by rw [side]; exact hu.2
  have s : 256 ≤ Q.s := by rw [side]; exact hu.1.2
  have nn := (net P (FHGR.Hof g) Q lam (Sc7.same M F q μ m) (by linarith) b sq
    (by rw [e];exact (ENNReal.ofReal_pos.mpr ll).ne') ad.1).1
  have n : ((netCount Q lam).natAbs:ℝ) ≤ K*u^(2+3*P.σ) := by
    rw [Int.cast_natAbs,Int.cast_abs,← side]; exact nn
  have w := a u hu.1.1 L l M q μ m (netCount Q lam).natAbs (FHGR.Hof g) (by positivity) n
  have one : 1 ≤ L := w.act.trans (mul_le_of_le_one_left ll.le w.frac)
  have vol : Q.vol ≤ 8*u^3 := by rw [← side];exact size_vol (sized sq s)
  have v := j d hd g y u hg hy u1 l
  refine ⟨cut F K D * L * u^3,by linarith [hu.1.2],?_,w,?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ (show 0 ≤ y.nm from Real.sqrt_nonneg _)) v
    change 10 * (cut F K D * L * u^3) + 8*Q.vol ≤ (10*cut F K D + 64)*(L*u^3)
    linarith only [vol,mul_le_mul_of_nonneg_right one (show 0 ≤ u^3 by positivity)]
  · have z := (powers hf u1 q μ m M (FHGR.Hof g)).2.2
    exact covered u1 one vol p rfl w.side (n.trans (mul_le_mul_of_nonneg_left z hK.le))

#print axioms budget
end FH.Gc7

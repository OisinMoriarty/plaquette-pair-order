/- The activity test costs the original excess budget and the usual surface term. -/
import FH.I17_Witness
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
open FH.T
variable {Y : Fixd} {β γ L α Df0 CA q R₀ θ Z : ℝ} {W : Wit}
    {md : Mode} {ℓ : ℝ≥0∞} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.QG.SH.Gauge
variable {r u C L₁ L₂ : ℝ}

def bill (α L : ℝ) (c : Case) (W : Wit) (γ u : ℝ) :=
  α * c.D ^ c.P.δ * W.A c γ + L * (c.D^3 * u^(c.P.σ-1))

def Law (rk : RankRule) (Y : Fixd) (c : Case) (W : Wit) (γ α L C : ℝ) : Prop :=
  ∀ u, (mesh 0:ℝ) ≤ u → u ≤ c.D/2 →
  ∀ (ι : Type) (t : Boxes ι), (∀ i ∈ t.I, t.z i = 0) → t.b = W.b →
    W.E rk c (fun fl => BP.E (test Y Y.pst t W.Q fl)) ≤
      BP.E (bill α L c W γ u + C * (t.area u * u^c.P.σ))

theorem cost_bound (hα : 0 < α) (hL : 0 < L)
    (hc : 0 < c.D) (hu : 0 ≤ u) (hd : 1 ≤ c.D) (hy : 0 ≤ γ) (hδ : 0 ≤ c.P.δ)
    (hv : W.Q.vol ≤ 8*c.D^3)
    (hk : F7.units W.Q W.G W.Fl ≤ R₀ * c.D^c.P.δ * W.A c γ)
    (t : Boxes ι) (hz : ∀ i ∈ t.I, t.z i = 0) (hb : t.b = W.b) :
    cost α L C c W γ u t ≤
      bill (2*R₀+1+8*α) (8*L) c W γ u + C * (t.area u * u^c.P.σ) := by
  have hz' : t.bulk = 0 := by
    unfold Boxes.bulk
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [hz i hi,n3]
  have he : W.B + γ ≤ W.A c γ := by
    unfold Wit.A
    exact add_le_add_right (le_add_of_le_of_nonneg
      (le_add_of_le_of_nonneg (le_max_left _ _) (by positivity)) (by positivity)) _
  have hf : n3 W.b^2 * c.D^3 ≤ W.A c γ := by
    unfold Wit.A
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg
      (le_add_of_nonneg_left (le_max_right _ _)) (by positivity)) hy
  have ha : 0 ≤ W.A c γ := by unfold Wit.A;positivity
  have h1 := le_mul_of_one_le_left ha (Real.one_le_rpow hd hδ)
  have h2 := mul_le_mul_of_nonneg_left hv (show 0 ≤ α * n3 W.b^2 by positivity)
  have h3 := mul_le_mul_of_nonneg_left hv (show 0 ≤ L * u^(c.P.σ-1) by positivity)
  unfold cost Boxes.price bill
  rw [hb,hz',show -1+c.P.σ = c.P.σ-1 by ring]
  linarith only [hk,he,h1,h2,h3,mul_le_mul_of_nonneg_left (hf.trans h1) hα.le]

theorem field_eventual (hX : FixOk Y) (hs : FH.U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg)
    (hL : 0 < L) : ∀ᶠ n in atTop, n3 (ws n).b ≤ L := by
  filter_upwards [hs.sq.old.top.eventually_gt_atTop 0, (FH.U.hyp_a hs.sq.old hX).eventually
    (Metric.ball_mem_nhds 0 (show (0 : ℝ) < L / (|Cb| + 1) by positivity))] with n h0 a
  have p : 0 ≤ (cs n).a := (amp_pos _ _ h0).le
  replace a : dist (cs n).a 0 < L / (|Cb| + 1) := a
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg p,lt_div_iff₀ (by positivity)] at a
  exact (hs.ok n).fld.trans (by nlinarith [le_abs_self Cb])

#print axioms cost_bound
#print axioms field_eventual
end FH.I17

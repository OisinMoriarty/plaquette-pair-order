/- Normalize the suppressed-event test against the actual witness, after the pin gauge and flag refund. -/
import FH.I17_Upper
import FH.SH_KSeason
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

def cost (α L C : ℝ) (c : Case) (W : Wit) (γ : ℝ) (u : ℝ) (t : Boxes ι) :=
  2 * F7.units W.Q W.G W.Fl + t.price c.P α L C u W.Q - c.P.p * W.Q.vol + W.B + γ

theorem witness (h : Window rk X Cs ps Cb C₀ K) (hC : 0 < Cb) (hx : X.Ok)
    (hc : 0 ≤ Cs) (hp : 0 < ps) (pr : FH.U.SPrior rk (XF X Cs ps) c)
    (df : start (XF X Cs ps) Cs ps ≤ c.Df)
    (hw : FH.U.WitOk rk W c L₁) (hd : 512 ≤ c.D)
    (ho : Offer rk X c W β γ) (hb : n3 W.b ≤ smallField Cs ps)
    (hu : (mesh 0:ℝ) ≤ u) (hd' : u ≤ c.D/2)
    (t : Boxes ι) (h0 : ∀ i ∈ t.I, t.z i = 0) (ht : t.b = W.b) :
    W.E rk c (fun fl => BP.E (test (XF X Cs ps) ps t W.Q fl)) ≤
      BP.E (cost (2*FH.QG.SH.MF.quad X Cb C₀ K) (2 * surfaceC X C₀ K)
        (chargesC X Cs ps C₀ K (ps/4) * collar X.σ) c W γ u t) := by
  have h₀ : 0 < c.D := by linarith
  have hl : Large W.Q u := by
    obtain ⟨-,he,hr,ht⟩ := hw.cube.1
    rw [hw.cube.2] at hr ht
    norm_num [b₀,abs_le] at hr
    exact ⟨by linarith,by rw [←he];linarith,by linarith⟩
  have hu' := zero_lt_one.trans_le ((mesh_one 0).trans hu)
  have hy : u ≤ (1-X.X.cgap)*c.D := by
    linarith only [hd',h₀,mul_le_mul_of_nonneg_right (hx.x.gap.2.trans (min_le_right _ _)) h₀.le]
  have hq := upper h hC hc hp (prior pr ho.test ho.pay) df hu hy
    (show u ≤ c.D by linarith) (ho.price.down hx hu' (by linarith)) hl t h0
    (ht.symm ▸ hb) hw.graph hw.ch ho.wall ho.ext
  rw [ht] at hq
  let f := fun fl => BP.E (test (XF X Cs ps) ps t W.Q fl)
  have hδ : 0 ≤ c.P.δ := by rw [same_δ pr.same];exact (del hx).le
  have hd₀ := (Real.exp_pos _).le.trans pr.par.2.2.1
  have hflags := premium_units hw.flags hδ hd₀ (show 1 ≤ c.D by linarith) W.G
  have hg := (omit_flags rk c.P (gOf ho.pay) W.b c.Φ W.ext W.Q
    (FH.QG.SH.Gauge.strip W.wall) W.G ho.test W.Fl f).trans (mul_le_mul' (BP.E_le hflags) hq)
  rw [← BP.E_add] at hg
  refine le_trans ?_ (ho.expect hg)
  refine FH.E_mono _ _ fun fl => le_mul_of_one_le_left' ?_
  exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (mul_nonneg ho.rate (Nat.cast_nonneg _)))

#print axioms witness
end FH.I17

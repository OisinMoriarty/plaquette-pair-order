/- Charge all sources uniformly. The polynomial propagation radius consumes fifteen powers of D^σ. -/
import FH.I17_Trigger
import FH.P12_PinCost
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
open FH.QG.SH.MF.Tr
variable {p M : ℝ} {fl : FreeList} {t : Boxes ι} {μ : Mean}

theorem hot_paid (a : Sample rk c W) {n : ℕ} (hn : 256 ≤ n)
    (hp : W.E rk c (fun fl => ∑' z, penalty_hot n fl z) ≤ er L) (hL : 0 ≤ L) :
    Paid a.mean (fun fl => ((extras n fl).card:ℝ)) L := by
  refine Paid.of_meas (extras_meas n) hL ?_
  rw [a.eq]
  exact (FH.E_mono _ _ (fun fl => extras_le n fl hn)).trans hp

theorem paid_pins (h : Season Y rk c W β γ α L C M) (hy : FixOk Y) :
    Paid h.sample.mean (fun fl => (nPins fl:ℝ)) (pinPrice α L*W.A c γ) := by
  refine h.pins.shrink fun fl _ => ?_
  refine le_trans ?_ (le_mul_of_one_le_left (Nat.cast_nonneg _) (h.beta_one hy))
  exact Nat.cast_le.mpr (Nat.le_add_right ..)

theorem paid_edges (a : Sample rk c W) {R : ℝ}
    (h : F7.units W.Q W.G W.Fl ≤ R) (hw : FH.U.WitOk rk W c Cb)
    (hp : FH.U.SPrior rk Y c) : Paid a.mean (fun _ => (nFull W.Q W.G:ℝ)) R :=
  (Paid.const a.mean (Nat.cast_nonneg _)).cost ((le_add_of_nonneg_right
    (F7.load_nn hw.flags ((Real.exp_pos _).le.trans hp.par.2.2.1))).trans h)

def high (c : Case) (W : Wit) (γ : ℝ) :=
  c.D^(16*c.P.σ) * W.A c γ

theorem expansion (hd : 1 ≤ c.D) (hs : 0 < c.P.σ)
    (h : 0 ≤ W.A c γ) (hl : 0 ≤ L) (he : 0 ≤ α) (hi : 0 ≤ C) :
    2400*(Short17.N c:ℝ)^15 *
      (L*c.D^c.P.δ*W.A c γ + (α*W.A c γ + C*c.D^(2*c.P.δ)*W.A c γ)) ≤
    2400*(L+α+C)*high c W γ := by
  have e := show 0 ≤ c.P.δ by unfold Params.δ;positivity
  have k := zero_lt_one.trans_le hd
  have y := Real.one_le_rpow hd hs.le
  have p := Real.rpow_le_rpow_of_exponent_le hd (show c.P.δ ≤ c.P.σ by unfold Params.δ;linarith)
  have q := Real.rpow_le_rpow_of_exponent_le hd (show 2*c.P.δ ≤ c.P.σ by unfold Params.δ;linarith)
  have f : (Short17.N c:ℝ) ≤ c.D^c.P.σ := Nat.floor_le (by positivity)
  have a := pow_le_pow_left₀ (Nat.cast_nonneg _) f 15
  have b : (c.D^c.P.σ)^15*c.D^c.P.σ = c.D^(16*c.P.σ) := by
    rw [← Real.rpow_natCast _ 15,← Real.rpow_mul k.le,← Real.rpow_add k]
    congr 1
    push_cast
    ring
  refine (mul_le_mul (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2400))
    (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left p hl) h)
      (add_le_add (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right he y) h)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q hi) h)))
    (by positivity) (by positivity)).trans_eq ?_
  unfold high
  rw [← b]
  ring

#print axioms expansion
#print axioms paid_pins
end FH.I17

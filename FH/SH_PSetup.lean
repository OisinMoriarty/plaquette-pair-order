/-
  Model constants and all prior assumptions needed for the marked pressure on widths up to w.
-/
import FH.SH_PBare
import FH.F8_Last
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}

structure Setup (rk : RankRule) (X : FHG.Fix3) (Cs ps : ℝ) (c : Case)
    (Cb C₀ K w : ℝ) : Prop where
  prior : FH.U.SPrior rk (XF X Cs ps) c
  ok : X.Ok
  hm : FH.U.MeasOk rk
  bare : Bare rk c Cb C₀
  df : 256 ≤ c.Df
  c0 : 0 < C₀
  k1 : 1 ≤ K
  small : w ≤ (1-X.X.cgap)*c.D
  price : FH.F8.Price X w c.H c.Hact
  pins : w*c.g ≤ K

namespace Setup
variable (h : Setup rk X Cs ps c Cb C₀ K w)
include h

theorem same : SameP X.X.P₀ c.P := h.prior.same
theorem r0 : 256 ≤ c.r₀ := by linarith [bare_limit h.prior,h.df]
theorem paper : Paper rk c := by
  refine ⟨h.hm,h.prior.c11,?_,h.r0,?_⟩
  · rw [h.same.2.2.2.2.2.2.2.2.2]
    exact (show 1 ≤ 256 by norm_num).trans h.ok.x.kk.2.1
  · rw [same_δ h.same]
    exact (del h.ok).le

theorem smaller {v : ℝ} (hp : 0 < v) (hl : v ≤ w) : Setup rk X Cs ps c Cb C₀ K v :=
  { h with
    small := hl.trans h.small
    price := h.price.down h.ok hp hl
    pins := (mul_le_mul_of_nonneg_right hl (g_nonneg c)).trans h.pins}

theorem limits (hu : 1 ≤ s) (hs : s ≤ w) :
    er (cstar c.P * s ^ c.P.ξ₁) ≤ c.H ∧ B9 c.P s c.H c.Hact := by
  have hh := h.price.down h.ok (zero_lt_one.trans_le hu) hs
  rw [same_cstar h.same,same_ξ h.same]
  refine ⟨hh.high,?_,hh.window.2⟩
  rw [same_δ h.same]
  exact hh.window.1

theorem tilt (hs : 0 < s) (hl : s ≤ w) (hb : FHG.B10 X.X.P₀ w c.H b) :
    B10 c.P s c.H b := by
  unfold B10 amp
  rw [same_δ h.same,h.same.2.1,h.same.2.2.2.2.1,h.same.2.2.2.2.2.1]
  exact tilt_down h.ok hs hl hb

theorem toll_eq : toll c.P = toll X.X.P₀ := by
  unfold toll packC
  rw [h.same.1,h.same.2.2.2.2.2.2.2.2.2]

theorem prior_leaf (hQ : Q.IsCube) (hq : Q.s = s) (hs : 3/2*c.Df ≤ s) (hl : s ≤ w)
    (hb : FHG.B10 X.X.P₀ w c.H b) (G : Graph) :
    Bound rk c G (fixed c.P G b) Q s
      (1 + (c.P.p * Q.vol + X.X.C₁ * FHG.n3 b^2 * Q.vol + X.X.C₂ * s^(2+c.P.σ))) := by
  intro hg Fl hf lam E hw he
  have hu : 1 ≤ s := by linarith [h.df]
  obtain ⟨h₁,h₂⟩ := h.limits hu hl
  have hn := h.prior.P s hs (hl.trans h.small) Q c.H c.Hact b lam E G Fl hQ hq h₁ h₂
    (h.tilt (zero_lt_one.trans_le hu) hl hb) hw he hg.graph hg.price hf
  rw [fixed_mass rk c E Q (show plain lam from fun a ha => (hw a ha).1)]
  refine (FH.K.up_iff.mp hn).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  change c.P.p*Q.vol + X.X.C₁*FHG.n3 b^2*Q.vol + X.X.C₂*s^(2+c.P.σ) + 1/100 ≤ _
  linarith
end Setup

#print axioms Setup.prior_leaf
end FH.QG.SH.MF

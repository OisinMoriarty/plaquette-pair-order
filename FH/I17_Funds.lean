/- Uniform control of all propagation and suppression costs. -/
import FH.I17_Noise
import FH.Short17_Tight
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

theorem valid_of_live (s : Sample rk c W) (h : s.mean.live fl) :
    BP.Valid W.Q W.wall W.G fl := by
  have x : piece c W c.g fl ≠ 0 :=
    right_ne_zero_of_mul (left_ne_zero_of_mul (right_ne_zero_of_mul h.2))
  obtain ⟨z,⟨v,v₁,-⟩,-⟩ := FH.Fin.weight_ne x
  exact ⟨z,v,v₁⟩

theorem paid_possible (h : Season Y rk c W β γ α L C M) (hy : FixOk Y)
    (hs : 256 ≤ Short17.N c) (hw : FH.U.WitOk rk W c Cb)
    (hp : FH.U.SPrior rk Y c)
    (he : F7.units W.Q W.G W.Fl ≤ L₁*c.D^c.P.δ*W.A c γ)
    (ht : W.E rk c (fun fl => ∑' z, penalty_hot (Short17.N c) fl z) ≤
      er (L₂*c.D^(2*c.P.δ)*W.A c γ)) (hn : 0 ≤ L₁) (hm : 0 ≤ L₂) :
    Paid h.sample.mean (possible W (Short17.N c)) (2400*(L₁ + pinPrice α L + L₂)*high c W γ) := by
  have hd : 1 ≤ c.D := by linarith [h.large]
  have hk := zero_lt_one.trans_le h.one
  have hh := hot_paid h.sample hs ht (by positivity)
  have j := (paid_edges h.sample he hw hp).add ((paid_pins h hy).add hh)
  refine (j.mul (show 0 ≤ 2400*(Short17.N c:ℝ)^15 by positivity)).cost ?_
  exact expansion hd h.sigma hk.le hn (zero_le_one.trans (pinPrice_one h.quad h.skin)) hm

structure Funded (rk : RankRule) (Y : Fixd) (c : Case) (W : Wit) (γ α L C Z : ℝ) : Prop where
  sample : Sample rk c W
  delay : 256 ≤ Short17.N c
  gauge : 0 ≤ γ
  price : 0 < Y.pst
  law : Law rk Y c W γ α L C
  noise : Paid sample.mean (possible W (Short17.N c)) (Z*high c W γ)
  field : n3 W.b ≤ 1
  billA : 0 < α
  billL : 0 < L
  billC : 0 < C
  billZ : 0 < Z
  size : 512 ≤ c.D

def FundedSeq (rk : RankRule) (Y : Fixd) : Prop :=
  ∃ α > 0, ∃ L > 0, ∃ C > 0, ∃ Z > 0,
  ∀ {Df0 Cb CA q : ℝ} {ℓ : ℝ≥0∞} {md : Mode}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ},
    Threshold Y ≤ Df0 → 0 < q → FH.U.WSqv rk Y Df0 Cb CA q ℓ md cs ws gg →
    ∀ᶠ n in atTop, Funded rk Y (cs n) (ws n) (gg n) α L C Z

#print axioms paid_possible
#print axioms valid_of_live
end FH.I17

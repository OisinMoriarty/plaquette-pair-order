/- A uniform expected volume bound for every disjoint family meeting the aspect requirement. -/
import FH.I17_Funded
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

def ink (W : Wit) (n : ℕ) (I : Finset ι) (B : ι → Box) (fl : FreeList) :=
  ∑ i ∈ I, score n W fl (B i)

def volumePrice (Y : Fixd) (α L Z : ℝ) (c : Case) (W : Wit) (γ u : ℝ) (m : ℕ) :=
  (Y.pst/16)⁻¹ *
    (bill α L c W γ u + m + 1 + penalty Y Y.pst * (Z * high c W γ))

theorem Funded.paid (h : Funded rk Y c W γ α L C Z)
    (hm : (mesh 0:ℝ) ≤ u) (hd : u ≤ c.D/2)
    (hh : Family Y W.Q c.P.σ u C I B) :
    Paid h.sample.mean (ink W (Short17.N c) I B)
      (volumePrice Y α L Z c W γ u I.card) := by
  have hL := h.billL
  have hα := h.billA
  have hy := h.gauge
  have hp := h.price
  have hp' : 0 < Y.pst/16 := by positivity
  have hx : 0 < u := zero_lt_one.trans_le ((mesh_one 0).trans hm)
  have ht : 0 < c.D := by linarith [h.size]
  have hn : 0 ≤ bill α L c W γ u := by unfold bill Wit.A;positivity
  have a := h.law.paid h.sample h.field hm hd hh hn
  have b := a.add (h.noise.mul (penalty_pos Y Y.pst).le)
  refine (b.mul (inv_nonneg.mpr hp'.le)).shrink ?_
  intro fl _
  rw [le_inv_mul_iff₀ hp']
  exact score_sum hh.sep (by linarith [h.delay]) Y W fl

#print axioms Funded.paid
end FH.I17

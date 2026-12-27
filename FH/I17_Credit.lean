/- Compare every trial allowance to a common deterministic fraction of the parent allowance. -/
import FH.I17_Calendar
import FH.Ts17_Events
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
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ} {ρ : Cnd} {ph : Phase}
open FH.BP (ratio)
namespace Reserve
variable (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M)
include b

def credit (c : Case) (M : ℝ) := c.T / (2*M^13)

theorem credit_pos : 0 < credit c M := div_pos b.base (by have := b.rate.lt;positivity)

theorem credit_le (h : ρ.Ok c.P c.D ξ κ₀ W.Q) (hu : u ∈ ρ.sides) :
    credit c M ≤ (u^(-10*c.P.σ) * TT c.P c.H u)/2 := by
  have d := b.pos h hu
  have e := h.2.1 u hu
  have k := b.rate.k
  have m := b.rate.lt
  have p := b.base
  have sec := b.rate.security d e
  have t := b.rate.pay b.fixed b.same (h.1.trans (E17.side_min ρ hu)) e c.H
  have t' : c.T/M^3 ≤ TT c.P c.H u :=
    (div_le_div_of_nonneg_left p.le (by positivity) (pow_le_pow_left₀ k.le b.rate.up 3)).trans t
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right
    (mul_le_mul sec t' (by positivity) (by positivity)) (by norm_num : (0:ℝ) ≤ 2))
  unfold credit
  field_simp

theorem insurance (h : ρ.Ok c.P c.D ξ κ₀ W.Q) (hu : u ∈ ρ.sides)
    (s : V.s = u) (fl : FreeList) :
    Ts17.last rk c (W.h fl) V ≤ er ((credit c M)⁻¹) *
      er (Ts17.coldCost c.P V (candRec rk (W.h fl) V)) := by
  unfold Ts17.last
  split
  · rename_i v
    exact Ts17.rebate b.credit_pos ((b.credit_le h (s.symm ▸ hu)).trans v.2.le)
  exact zero_le _

theorem credit_cancel : (credit c M)⁻¹ * (2*c.T/M^19) = 4/M^6 := by
  have := b.base
  have := b.rate.lt
  unfold credit
  field_simp
  ring

#print axioms insurance
#print axioms credit_cancel
end Reserve
end FH.I17

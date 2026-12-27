/- No exchange of history and side integrals is needed. One majorant works on all sides and phases. -/
import FH.I17_Credit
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
variable {f : ℕ → FreeList → ℝ}

theorem all_cost (k : ∀ j, b.Meets j (f j)) :
    Paid b.laws.sample.mean (fun fl => ∑ j ∈ levels c, f j fl) (2*c.T/M^19) :=
  (Paid.sum (levels c) (f:=f) (C:=fun _ => 2*c.T/M^20)
    (fun j _ => (k j).1)).cost b.sum_cost

theorem all_env (k : ∀ j, b.Meets j (f j)) (hl : b.laws.sample.mean.live fl)
    (h : ρ.Ok c.P c.D ξ κ₀ W.Q) (hp : ρ.law ph ≠ 0) (hu : u ∈ ρ.sides) :
    R12.Env ρ.κ u (fun v => let V := cand ph ρ.x u v
      er (Ts17.coldCost c.P V (candRec rk (W.h fl) V))) (er (∑ j ∈ levels c, f j fl)) := by
  have x := Grid.env_sum (levels c) (fun j => f j fl) (fun j _ => (k j).2.1 fl)
    (fun j v => er (Grid.level rk c.P W fl j (cand ph ρ.x u v)))
    (fun j _ => (k j).2.2 fl hl ρ h ph hp u hu)
  refine Grid.env_cube x ?_
  intro v _
  have d : 0 < (cand ph ρ.x u v).s := b.pos h hu
  exact (ENNReal.ofReal_le_ofReal (calendar rk W fl d (h.2.1 u hu))).trans_eq
    (ENNReal.ofReal_sum_of_nonneg (fun j _ => Grid.level_nn rk c.P W fl j d))

theorem mixed (k : ∀ j, b.Meets j (f j)) (hl : b.laws.sample.mean.live fl)
    (h : ρ.Ok c.P c.D ξ κ₀ W.Q) :
    ρ.avg (Ts17.last rk c (W.h fl)) ≤
      er ((credit c M)⁻¹ * (∑ j ∈ levels c, f j fl)) := by
  have d := E17.side_pos b.rate.big b.rate.k h
  refine E17.avg_upper d (b.k.trans_le h.2.2.2.1) h.2.2.1 ?_
  intro ph hp u hu
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr b.credit_pos.le)]
  exact (Grid.env_cube (Grid.env_scalar _ (b.all_env k hl h hp hu))
    fun _ _ => b.insurance h hu rfl fl).le

#print axioms mixed
#print axioms all_cost
end Reserve
end FH.I17

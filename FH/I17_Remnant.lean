/- The remaining portion of test 6 has expectation at most four inverse sixth powers of the short-clock scale. -/
import FH.I17_Mixed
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

theorem remnant (h : ρ.Ok c.P c.D ξ κ₀ W.Q) :
    W.EC rk c ρ (Ts17.last rk c) ≤ er (4/M^6) := by
  choose f k using b.per_level
  have x := (b.all_cost k).mul (inv_nonneg.mpr b.credit_pos.le)
  unfold Wit.EC
  rw [← b.laws.sample.eq,← b.credit_cancel]
  exact (b.laws.sample.mean.mono (fun _ hl => b.mixed k hl h)).trans x.le

#print axioms remnant
end Reserve
end FH.I17

/- Uniform reserves available at a sufficiently late term of a witness sequence. -/
import FH.I17_Rate
import FH.I17_Level
import FH.Ts17_Gain
import FH.Cn17_Admissible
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

structure Reserve (rk : RankRule) (Y : Fixd) (c : Case) (W : Wit)
    (γ α L C Z Cb ξ κ₀ M : ℝ) : Prop where
  laws : Funded rk Y c W γ α L C Z
  ok : FH.U.WitOk rk W c Cb
  fixed : FixOk Y
  same : SameP Y.P₀ c.P
  rate : Ts17.Rates c.P c.D M
  grain : (c.P.B:ℝ) ≤ c.D
  wide : 1 ≤ ratio c.P
  large : 576 ≤ M
  fee : 512*C ≤ Y.pst * Short17.N c
  room : 20 + 2*M^2 ≤ ξ*c.D
  k : 0 < κ₀
  spend : W.A c γ ≤ M*c.T
  limit : 6 * R12.spread (ratio c.P) κ₀ * Grid.factor Y α L Z ≤ M

namespace Reserve
variable (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M)

theorem base (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M) : 0 < c.T :=
  lt_of_lt_of_le (by have := b.rate.lt;have := b.rate.d;positivity) (b.rate.den c.H)

theorem depth (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M) :
    (Short17.N c:ℝ) ≤ M := by
  rw [b.rate.eq]
  have := b.rate.d
  exact Nat.floor_le (by positivity)

theorem volume (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M) :
    W.Q.vol ≤ 8*c.D^3 := by
  have hv := cube_vol b.ok.cube.1 (by rw [b.ok.cube.2];linarith [b.laws.size])
  rw [b.ok.cube.2] at hv
  have := b.rate.d
  exact hv.2.trans (by linarith [show 0 ≤ c.D^3 by positivity])

def Meets (b : Reserve rk Y c W γ α L C Z Cb ξ κ₀ M) (j : ℕ) (f : FreeList → ℝ) : Prop :=
  Paid b.laws.sample.mean f (2*c.T/M^20) ∧ (∀ fl, 0 ≤ f fl) ∧
  ∀ fl, b.laws.sample.mean.live fl → ∀ ρ : Cnd, ρ.Ok c.P c.D ξ κ₀ W.Q →
    ∀ ph, ρ.law ph ≠ 0 → ∀ u ∈ ρ.sides,
      R12.Env ρ.κ u (fun v => er (Grid.level rk c.P W fl j (cand ph ρ.x u v))) (er (f fl))

include b
theorem lower (h : ρ.Ok c.P c.D ξ κ₀ W.Q) (hu : u ∈ ρ.sides) : c.D ≤ ratio c.P * u := by
  rw [mul_comm]; exact (div_le_iff₀ b.rate.k).mp (h.1.trans (E17.side_min ρ hu))

theorem pos (h : ρ.Ok c.P c.D ξ κ₀ W.Q) (hu : u ∈ ρ.sides) : 0 < u :=
  pos_of_mul_pos_right (b.rate.d.trans_le (b.lower h hu)) b.rate.k.le

theorem margin {g : Grid} (hg : g.n = Short17.N c)
    (h : ρ.Ok c.P c.D ξ κ₀ W.Q) (hp : ρ.law ph ≠ 0)
    (hu : u ∈ ρ.sides) (v : V3) (hv : v ∈ cubeS ρ.κ u) :
    g.Margin W.Q (cand ph ρ.x u v) := by
  have q : g.ht ≤ M^2 := by unfold Grid.ht;rw [hg];exact pow_le_pow_left₀ (by positivity) b.depth 2
  have z : 20 + 2*g.ht ≤ ξ*c.D := by linarith [b.room]
  intro a ha x hx
  apply h.2.2.2.2.2 u hu ph v hp hv a ha
  exact ⟨hx.1.trans z,hx.2.1.trans z,hx.2.2.trans z⟩

#print axioms base
#print axioms margin
end Reserve
end FH.I17

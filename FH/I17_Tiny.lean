/- On the fine levels the deterministic cost of every tile fits the allowance. -/
import FH.I17_Mesh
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

theorem small_cost (h : pitch c j₀ < reach (Short17.N c)) :
    6*c.D^2*Grid.tall c.P c.D j₀ ≤ 2*c.T/M^20 := by
  have m := b.rate.lt
  have d := b.rate.d
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ ((b.rate.den c.H).trans (le_mul_of_one_le_left b.base.le (by norm_num)))
  calc
    _ ≤ 6*c.D^2*(96*M^6)*M^20 := by gcongr; exact b.bottom h
    _ = c.D^2 * (576*M^26) := by ring
    _ ≤ c.D^2 * (M*M^26) := by gcongr;exact b.large
    _ ≤ c.D^2 * M^50 := by rw [←pow_succ'];gcongr;exact b.rate.one;decide

theorem small (h : pitch c j₀ < reach (Short17.N c)) : ∃ f, b.Meets j₀ f := by
  have z : 0 ≤ 6*c.D^2*Grid.tall c.P c.D j₀ :=
    mul_nonneg (by positivity) (Grid.tall_nn _ b.rate.d _)
  refine ⟨fun _ => _,(Paid.const _ z).cost (b.small_cost h),fun _ => z,?_⟩
  intro fl _ ρ hp ph _ u hu
  have m := b.pos hp hu
  have d : 0 < ρ.κ := b.k.trans_le hp.2.2.2.1
  rw [←mul_one (6*c.D^2*Grid.tall c.P c.D j₀)]
  refine Grid.cap_level m b.rate.z.le (hp.2.1 u hu) zero_le_one ?_
  intro T _
  refine Grid.env_cube (Grid.env_const (mul_pos d m) _) ?_
  intro v _
  unfold Grid.hazard
  split <;> simp

#print axioms small
end Reserve
end FH.I17

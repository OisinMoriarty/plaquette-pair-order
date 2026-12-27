/- Choose the grid before sampling a phase, side or history. -/
import FH.I17_Reserve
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

def pitch (c : Case) (j : ℕ) := ⌊(c.D / 2^j) / (16 * ratio c.P)⌋₊

theorem below (j : ℕ) :
    16 * ratio c.P * pitch c j ≤ c.D/2^j := by
  have := b.rate.d
  have := b.rate.k
  rw [mul_comm]
  exact (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))

theorem above (j : ℕ) :
    c.D / 2^j ≤ 16*ratio c.P*((pitch c j:ℝ)+1) := by
  have := b.rate.k
  rw [mul_comm]
  exact ((div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)).le

theorem bottom (h : pitch c j₀ < reach (Short17.N c)) :
    Grid.tall c.P c.D j₀ ≤ 96 * M^6 := by
  have h' : (pitch c j₀:ℝ)+1 ≤ 6*(Short17.N c:ℝ)^5 := by
    exact_mod_cast (show pitch c j₀+1 ≤ 6*(Short17.N c)^5 from h)
  have e := b.rate.k
  have y := b.rate.lt
  refine (min_le_left ..).trans ((b.above _).trans ?_)
  calc
    _ ≤ 16 * M * (6*M^5) := by
      apply mul_le_mul (by gcongr;exact b.rate.up) ?_ (by positivity) (by positivity)
      exact h'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) b.depth 5)
        (by norm_num))
    _ = _ := by ring

theorem upper {g : Grid} (h : g.d = pitch c j₀) :
    Grid.tall c.P c.D j₀ ≤ 32*M*g.d := by
  have t : (pitch c j₀:ℝ)+1 ≤ 2*g.d := by rw [← h];linarith [g.width_one]
  have e := b.rate.k
  have y := b.rate.lt
  refine (min_le_left ..).trans ((b.above _).trans ?_)
  calc
    _ ≤ 16 * M * (2*g.d) := mul_le_mul (by gcongr;exact b.rate.up) t (by positivity) (by positivity)
    _ = _ := by ring

theorem clear {g : Grid} (h : g.d = pitch c j₀) : (g.d:ℝ) ≤ c.D/2 := by
  have t := (b.below j₀).trans
    (div_le_self b.rate.d.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)))
  rw [←h] at t
  linarith only [t,mul_le_mul_of_nonneg_right b.wide (Nat.cast_nonneg g.d),(Nat.cast_nonneg g.d : (0:ℝ) ≤ g.d)]

theorem panel {g : Grid} (h : g.d = pitch c j₀) (low : c.D ≤ ratio c.P * u) :
    16*g.d ≤ u / 2^j₀ := by
  apply le_of_mul_le_mul_left _ b.rate.k
  rw [h,←mul_div_assoc]
  exact (le_of_eq (by ring)).trans ((b.below j₀).trans
    (div_le_div_of_nonneg_right low (by positivity)))

#print axioms bottom
#print axioms upper
#print axioms panel
end Reserve
end FH.I17

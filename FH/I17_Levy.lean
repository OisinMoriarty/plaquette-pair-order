/- Aspect and counting estimates for one family of disjoint slabs. -/
import FH.I17_Grid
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
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.QG.SH.Gauge
namespace Grid
variable (g : Grid) {p q : Cell} {a b : ℤ} {s₀ : ℝ}

theorem ht_one : 1 ≤ g.ht := by
  have : (1 : ℝ) ≤ g.n := by exact_mod_cast g.hn
  exact one_le_pow₀ this

theorem width_one : (1:ℝ) ≤ g.d := by exact_mod_cast g.hd

theorem ht_le (h : reach g.n ≤ g.d) : g.ht ≤ g.d := by
  unfold ht
  exact_mod_cast calc
    g.n^2 ≤ g.n^5 := pow_le_pow_right₀ g.hn (by decide)
    _ ≤ g.d := by unfold reach at h;omega

theorem fee (hc : 0 < C)
    (hd : reach g.n ≤ g.d) (hn : (g.d:ℝ)^σ ≤ 2*g.n)
    (h : 512*C ≤ Y.pst*g.n) (Q : Box) :
    Family Y Q σ g.d C (g.cells Q) g.slab := by
  refine ⟨g.sep _,fun _ i => g.mem.mp i,?_⟩
  intro p _
  rw [g.wide,g.vol]
  refine le_trans (b := C*((4*g.d)^2*(2*g.n))) ?_ ?_
  · have := g.ht_pos
    gcongr
    linarith [g.ht_le hd]
  unfold ht
  linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (g.d:ℝ)^2*g.n by positivity)]

#print axioms fee

theorem mul_rate (σ : ℝ) : (g.d:ℝ) * g.d^(σ-1) = g.d^σ := by
  have d : (g.d:ℝ) ≠ 0 := (zero_lt_one.trans_le g.width_one).ne'
  rw [mul_comm,Real.rpow_sub_one d,div_mul_cancel₀ _ d]
theorem rate_one (hs : 0 < σ) (hd : (g.d:ℝ) ≤ D) :
    1 ≤ D^3 * g.d^(σ-1) := by
  refine (Real.one_le_rpow g.width_one hs.le).trans ?_
  rw [← g.mul_rate σ]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact hd.trans (le_self_pow₀ (g.width_one.trans hd) (by decide))

theorem count (hs : 0 < σ) (hQ : Q.vol ≤ 8*D^3) :
    ((g.cells Q).card:ℝ) ≤ 8*(D^3 * g.d^(σ-1)) := by
  have d := g.width_one
  have t : (g.d:ℝ) ≤ (g.d:ℝ)^2*g.ht :=
    (le_self_pow₀ d (by decide)).trans (le_mul_of_one_le_right (by positivity) g.ht_one)
  have k := (g.bound (g.cells Q) (Q:=Q) fun _ i => g.mem.mp i).trans hQ
  refine (le_mul_of_one_le_right (Nat.cast_nonneg _) (Real.one_le_rpow d hs.le)).trans ?_
  rw [← g.mul_rate σ,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left t (by positivity)).trans k)
    (by positivity)

#print axioms count
end Grid
end FH.I17

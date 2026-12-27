/-
  Chop the one long side of a strip into blocks of length at most the current depth.
-/
import FH.SH_TQuadratic
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr
open FH
local notation "er" => ENNReal.ofReal

variable {μ : Mean} {ι : Type} {I : Finset ι}
variable {A B C D U V W K L M α β γ δ ε r s t σ : ℝ}
variable {n m k a b u v d : ℕ}

variable {x y z : Pos} {f g e : Sheet} {S : Finset Pos} {i j : Pos}

variable {F : Field} {P : Sheet}

theorem extend (x : Pos) (f : ℕ → Sheet)
    (pair : ∀ a b, f (a+b) = f a + slide (a•x) (f b))
    (hn : 0 < n) (ha : 0 ≤ α) (hc : 0 ≤ C)
    (h : ∀ a ≤ n, Uniform μ S e (f a) (n*α) (n*C)) (a : ℕ) :
    Uniform μ S e (f a) ((a+n:ℝ)*α) ((a+n:ℝ)*C) := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases hl : a ≤ n
    · exact (h a hl).bound
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) ha)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hc)
    · have ht := (h n le_rfl).add ((ih (a-n) (by omega)).tr (n•x))
      rw [←pair,Nat.add_sub_of_le (by omega : n ≤ a),Nat.cast_sub (by omega : n ≤ a)] at ht
      exact ht.bound (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Linear.long_y (h : Linear μ S f r δ A B σ) (he : Unit e) (hn : 0 < n)
    (hr : 2*(n:ℝ) ≤ r) (hd : d ≤ n) (hb : b ≤ 2*n)
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (a : ℕ) :
    Uniform μ S e (roll X d (plate a b f)) ((a+n:ℝ)*(δ*n^2))
      ((a+n:ℝ)*(n^2*Patch.rate A B σ n)) := by
  refine extend Y (fun a => roll X d (plate a b f)) ?_ hn (by positivity)
    (by unfold Patch.rate;positivity) ?_ a
  · intro s t
    dsimp only [plate]
    rw [roll_add,map_add,←slide_roll]
  · intro s hs
    have t := h e he n hn (by linarith) d s b (by omega) (by omega) hb
    exact t.bound (le_of_eq (by ring)) (le_of_eq (by ring))

theorem Linear.long_z (h : Linear μ S f r δ A B σ) (he : Unit e) (hn : 0 < n)
    (hr : 2*(n:ℝ) ≤ r) (hd : d ≤ n) (ha : a ≤ 2*n)
    (hδ : 0 ≤ δ) (hA : 0 ≤ A) (hB : 0 ≤ B) (b : ℕ) :
    Uniform μ S e (roll X d (plate a b f)) ((b+n:ℝ)*(δ*n^2))
      ((b+n:ℝ)*(n^2*Patch.rate A B σ n)) := by
  refine extend Z (fun b => roll X d (plate a b f)) ?_ hn (by positivity)
    (by unfold Patch.rate;positivity) ?_ b
  · intro s t
    dsimp only [plate]
    rw [roll_add,map_add,map_add,←slide_roll,←slide_roll]
  · intro s hs
    have t := h e he n hn (by linarith) d a s (by omega) ha (by omega)
    exact t.bound (le_of_eq (by ring)) (le_of_eq (by ring))

#print axioms Linear.long_y
#print axioms Linear.long_z
end FH.QG.SH.MF.Tr

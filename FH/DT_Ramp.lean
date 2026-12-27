/-
The continuous occupation margin carried by an event is the fraction of its slot remaining after its stamp. The weighted flows have total variation at most twice the event count.
-/
import FH.DT_Errors
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

variable {N : ℕ} {y : Site} {U : ℕ → ℝ}

open Squares
variable {Φ : ℕ → History → ℝ} {w : V3_D} {A' C V C₃ : ℝ}

variable {α β : Type} {C' D E : ℝ}

variable {r : ℝ}

def tick (m L : ℕ) [NeZero L] (t u : ℝ) (k : ZMod L) :=
  (rr m t u - time m L t k.val) / dt m L
def left (m L : ℕ) [NeZero L] (t u : ℝ) (k : ZMod L) := min 1 (max 0 (1-tick m L t u k))
def flow (m L : ℕ) [NeZero L] (t : ℝ) (p : Bool) (e : TE) (z : Grid m L) : ℝ :=
  left m L t e.1 z.2 * (atom m L t p z e:ℝ)
def margin (m L : ℕ) [NeZero L] (t : ℝ) (p : Bool) (h : THist) (z : Grid m L) :=
  (h.2.map fun e => flow m L t p e z).sum
def err (m L : ℕ) [NeZero L] (t : ℝ) (h : THist) :=
  delta (d m L true) (margin m L t true h) + delta (d m L false) (margin m L t false h)

theorem tick_slot (a : t ∈ Set.Ico 0 (dt m L)) (k : ZMod L)
    (b : 0 < u) (b' : u < m) (e : ∀ i < L, u ≠ time m L t i)
    (hs : slot m L t u = k) : tick m L t u k ∈ Set.Ico 0 1 := by
  obtain ⟨lo,hi⟩ := (slot_window a k b b' e).1 hs
  rw [time_add,Nat.cast_one,one_mul] at hi
  exact ⟨div_nonneg (sub_nonneg.2 lo) (positive _ _).le,
    (div_lt_one (positive _ _)).2 (by linarith)⟩

theorem jump (p : Bool) (e : FreeEvent) : |(Jm p e:ℝ)| ≤ 2 := by
  cases e with
  | pin => simp [Jm]
  | move _ _ a _ b _ =>
    have u : |a.n - b.n| ≤ 2 := by cases a <;> cases b <;> decide
    simp only [Jm]
    split
    · exact_mod_cast u
    · simp

theorem vary_one (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (p : Bool) (e : TE) :
    variation (flow m L t p e) ≤ 2 := by
  rw [variation,Finset.sum_eq_single_of_mem (arrival m L t p e) (Finset.mem_univ _)]
  · simp only [flow,atom,if_true,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_le]; unfold left; constructor <;> simp)).trans (jump _ _)
  · intro z _ ne
    simp [flow,atom,Ne.symm ne]

theorem vary_sum {M : Type} [AddCommGroup M] [Fintype M] {I : Type} (l : List I) (f : I → M → ℝ)
    (b : ∀ e, variation (f e) ≤ 2) :
    variation (fun z => (l.map fun e => f e z).sum) ≤ 2 * l.length := by
  induction l with
  | nil => simp [variation]
  | cons e l ih =>
    have u := (va (f e) (fun z => (l.map fun e => f e z).sum)).trans (add_le_add (b e) ih)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine u.trans_eq ?_
    ring

theorem vary_margin (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (p : Bool) (h : THist) :
    variation (margin m L t p h) ≤ 2 * h.2.length :=
  vary_sum h.2 (flow m L t p) (vary_one m L t p)

theorem vary_stream (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (p : Bool) (h : THist) :
    variation (stream m L t h p) ≤ 2 * h.2.length := by
  unfold stream
  simp only [Int.cast_list_sum,List.map_map,Function.comp_def]
  refine vary_sum h.2 (fun e z => (atom m L t p z e:ℝ)) fun e => ?_
  rw [variation,Finset.sum_eq_single_of_mem (arrival m L t p e) (Finset.mem_univ _)]
  · simpa only [atom,if_true] using jump p e.2
  · intro z _ ne
    simp [atom,Ne.symm ne]
end Net
end FH.DT
#print axioms FH.DT.Net.vary_margin
#print axioms FH.DT.Net.vary_stream


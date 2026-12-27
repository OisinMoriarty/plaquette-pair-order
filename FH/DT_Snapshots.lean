/-
Measurability of fixed-phase current and checkerboard observations, with arbitrary event stamps and all translates at once.
-/
import FH.DT_Packed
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

def Seen {α : Type} (X : THist → α) : Prop :=
  ∀ (w : Word) (n : ℕ) (ev : Fin n → FreeEvent), Dm (fun ts => X (tH w ts ev))
variable {α β γ : Type}
theorem Seen.out {X : THist → ℝ≥0∞} (p : Seen X) : HM X := fun w n ev => (p w n ev).measb
theorem Seen.use {X : THist → α} (p : Seen X) (f : α → β) : Seen (fun h => f (X h)) :=
  fun w n ev => (p w n ev).comp f
theorem Seen.pair {X : THist → α} {Y : THist → β} (p : Seen X) (q : Seen Y) :
    Seen (fun h => (X h,Y h)) := fun w n ev => (p w n ev).pair (q w n ev)

theorem seen_pi [Fintype α] {F : THist → α → β} (p : ∀ i, Seen (fun h => F h i)) :
    Seen F := by
  intro w n ev
  let e := Fintype.equivFin α
  have a : Dm (fun ts i => F (tH w ts ev) (e.symm i)) :=
    Dm.pi fun i => p (e.symm i) w n ev
  simpa only [Equiv.symm_apply_apply] using a.comp (fun g i => g (e i))

theorem seen_lim (m : ℕ) (u : ℝ) : Seen (fun h => h.word m u) := by
  intro w n ev
  unfold THist.word
  simp only [timed_eq]
  exact word_dm measurable_id measurable_const w (sort_dm measurable_id _)

theorem seen_stream (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (p : Bool) : Seen (fun h => stream m L t h p) := by
  refine seen_pi fun z => ?_
  intro w n ev
  have s (i : Fin n) : Dm (fun ts : Fin n → ℝ => (⌊(ts i-t)/dt m L⌋ : ℤ)) := by
    have e : Measurable (fun x : ℝ => (⌊x⌋ : ℤ)) := Monotone.measurable
      (fun _ _ h => Int.floor_mono h)
    have y : Measurable (fun ts : Fin n → ℝ => (ts i - t)/dt m L) := by fun_prop
    exact Dm.of_countable (e.comp y)
  have v (i : Fin n) : Dm (fun ts : Fin n → ℝ => atom m L t p z (ts i,ev i)) :=
    (s i).comp (fun a => if (coord m (nbr (src (0,ev i)) p),(a:ZMod L)) = z then Jm p (ev i) else 0)
  unfold stream
  simp only [tH2,List.map_map,Function.comp_def]
  exact (Dm.list (List.finRange n) v).comp fun l => ((l.sum:ℤ):ℝ)

theorem seen_standing (P : Params) (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) :
    Seen (fun h => standing P m L t h) := by
  refine seen_pi fun z => ?_
  exact (seen_lim m (time m L t z.2.val)).use (fun v => ((v (origin z.1)).n:ℝ)-P.ν)

theorem seen_chip (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (i : ℕ) :
    Seen (chip m L t i) := by
  refine seen_pi fun z => ?_
  exact (seen_lim m (time m L t z.2.val)).use (fun v =>
    if frozen (patch i) (fun x => v (origin (z.1 + coord m x))) then (1:ℝ) else 0)

theorem seen_ice (m L : ℕ) [NeZero m] [NeZero L] (t : ℝ) (i : ℕ) :
    Seen (ice m L t i) :=
  (seen_chip m L t i).use fun v => ∑ z, v z
end Net
end FH.DT
#print axioms FH.DT.Net.seen_stream
#print axioms FH.DT.Net.seen_ice


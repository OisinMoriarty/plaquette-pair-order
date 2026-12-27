/-
Choose an order and a positive-volume family of windows per core record, retaining the measure in the exact units of the integral.
-/
import FH.C8_Available
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
namespace Wall
open Finset Classical
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile
  old layer Good amount mem_layer mem_old diff plane side Port xp yp tile_box tile_card
  oriented paint child paint_children child_bounds valAt val_root val_children actual_flux add_down)
variable {Q V W : Box} {k m n b : ℕ} {P : Params} {c : DConst} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u y : N3} {f : Face}
    {p : ZMod 2} {N : ℤ} {l r : Record} {x : Site} {t : ℝ} {T : Tile} {E : List Ev}
    {w : ℝ → Word}
open FH.QG.SH.B (InSlot Through event)
variable {i j : Entry k n F Fp} {t' : ℝ} {a : Action} {hk : 5 ≤ k}
open FH.QG.SH.B (Play mem_side tile_side)
variable {s : Entry k (dep P V k) F Fp → ℝ} {lam : Record} {L : List Ev}
    {x : Tag k (dep P V k)} {z : Fin 2}

open FH.QG.SH.B (Pick hv_time)
variable {r₀ : Record} {Cm δ : ℝ}
variable {w₀ : ℝ → Word} {v : V3_D} {ω a₀ ε M : ℝ}
    {d : CoreDatum} {ts : Fin d.n → ℝ} {l₀ : Face → ℝ}

open FH.QG.SH.B (play_of ordered_slots)
variable {C₅ : ℝ}


def events (Q V : Box) (Pal : Palette) {b : ℕ} (e : Fin b ≃ Entry k n F Fp) :=
  fun i => event (stdE Q V Pal (e i))

def Order (Q V : Box) (Pal : Palette) (lam : Record) (d : CoreDatum)
    (ts : Fin d.n → ℝ) {b : ℕ} (e : Fin b ≃ Entry k n F Fp) (Sl : Set (Fin b → ℝ)) :=
  ∀ t ∈ Sl, StrictMono t ∧ Chosen Q V Pal lam d ts (fun i => t (e.symm i))
namespace Schedule
variable (g : Scene Pal P c Q V k hk lam l₀ a₀ ω v d ts)
local notation "rr" => (inherited lam d ts)
local notation "Wo" => (cell Q V k u)
local notation "dd" => (delta V.s)
include g

theorem δpos : 0 < dd := by
  unfold delta
  have h0 : 0 < V.s := by linarith [g.vpos]
  positivity

theorem choose (ex : ExpOk P) (law : Law Pal P c Q V k F A)
    (hs : roomCost k ≤ Pal.len * V.s^3) (Fp : Fin 3 → N3 → ZMod 2) :
    ∃ (b : ℕ) (e : Fin b ≃ Entry k (dep P V k) F Fp) (Sl : Set (Fin b → ℝ)),
      (b:ℝ) ≤ budget k * V.s^2 ∧ Sl.Nonempty ∧ MeasurableSet Sl ∧
      er (dd^b) ≤ volume Sl ∧ Order Q V Pal lam d ts e Sl := by
  let K := Entry k (dep P V k) F Fp
  obtain ⟨e,Sl,me,hv,h⟩ := ordered_slots (K:=K) (stdLo Q V Pal) (fun _ => Pal.len)
    (fun _ => dd) (fun _ => δpos g) (fun _ => Pal.hlen)
    (clocks lam d ts) (fun _ => available (Fp:=Fp) g ex law hs)
  have v : er (dd^(Fintype.card K)) = volume Sl := by
    rw [hv, ENNReal.ofReal_pow (δpos g).le, prod_const, card_univ]
  have ne : Sl.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he,measure_empty] at v
    exact (ENNReal.ofReal_pos.mpr (pow_pos (δpos g) _)).ne' v
  exact ⟨_,e,Sl,law.count,ne,me,v.le,h⟩


variable {Z₀ : ℕ} {Sl : Set (Fin Z₀ → ℝ)}
    {e : Fin Z₀ ≃ Entry k (dep P V k) F Fp}

variable (law : Law Pal P c Q V k F A) (o : Order Q V Pal lam d ts e Sl)
include law o
theorem realize {t : Fin Z₀ → ℝ} (ht : t ∈ Sl) :
    Reads Pal P c Q V k A rr (fun i => t (e.symm i)) (lst t (events Q V Pal e)) :=
  ⟨law,fun _ hu _ hb => g.inherited_good hu hb,(o _ ht).2.slot,
    play_of e (o _ ht).1,(o _ ht).1.injective.comp e.symm.injective⟩

theorem passes_free {t : Fin Z₀ → ℝ} (ht : t ∈ Sl) :
    StrictMono t ∧ ∀ j, passes univ (boxes Q V k hk) Q (Sm3 (grid Q V k)) (t j) (events Q V Pal e j) ∧
       ¬ Kc (coreBox V k hk) (t j) (events Q V Pal e j) ∧ ∀ i, t j ≠ ts i := by
  obtain ⟨ht,hp⟩ := o t ht
  refine ⟨ht,fun j => ?_⟩
  have a := hp.slot (e j)
  simp only [Equiv.symm_apply_apply] at a
  have q := law.crosses a
  refine ⟨q.1,q.2,fun i he => ?_⟩
  have m : ts i ∈ clocks lam d ts := by
    rw [clocks,datum_clock]
    exact mem_union.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  have hx := hp.avoid (e j) (ts i) m
  simp only [Equiv.symm_apply_apply,he,sub_self,abs_zero] at hx
  exact (δpos g).not_ge hx

end Schedule
end Wall
end FH.C8
#print axioms FH.C8.Wall.Schedule.choose
#print axioms FH.C8.Wall.Schedule.realize
#print axioms FH.C8.Wall.Schedule.passes_free

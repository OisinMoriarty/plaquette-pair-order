/-
The total set of forbidden times is at most a constant times the cube of the reference side. Only this coarse estimate is needed for the windows.
-/
import FH.C8_OldSize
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


def oldCap (k : ℕ) := 28 * ((2:ℝ)^k)^3
def roomCost (k : ℕ) := 4 * (oldCap k + budget k + 2)
namespace Schedule
variable (g : Scene Pal P c Q V k hk lam l₀ a₀ ω v d ts)
local notation "rr" => (inherited lam d ts)
local notation "Wo" => (cell Q V k u)
local notation "dd" => (delta V.s)
include g

theorem sum_clocks :
    (clocks lam d ts).card ≤ lam.acts.length + d.n := by
  unfold clocks
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · simpa using (List.toFinset_card_le (lam.acts.map (·.t)))
  · rw [datum_clock]
    simpa using (List.toFinset_card_le (List.ofFn ts))

theorem count_old (e : ExpOk P) :
    ((clocks lam d ts).card : ℝ) ≤ oldCap k * V.s^3 := by
  have he := g.old_sum (fun _ => (1:ℝ))
  have one (a : List Action) : (a.map (fun _ => (1:ℝ))).sum = a.length := by
    induction a with
    | nil => simp
    | cons _ _ ih => simp [ih,add_comm]
  simp only [one] at he
  have hh : (rr).acts.length = lam.acts.length + d.n := by simp [inherited,C8.outer]
  rw [hh] at he
  refine (Nat.cast_le.mpr (sum_clocks g)).trans ?_
  rw [← he]
  refine (sum_le_sum (g:=fun _ => 28 * V.s^3) (fun _ hu => each_count g hu e)).trans ?_
  rw [sum_const,nsmul_eq_mul,oldCap,mul_assoc]
  have hlen : ((skin (2^k)).card:ℝ) ≤ ((2:ℝ)^k)^3 := by
    exact_mod_cast (show (skin (2^k)).card ≤ (2^k)^3 by rw [card_skin];omega)
  have h0 := g.vpos
  calc
    _ ≤ ((2:ℝ)^k)^3 * (28 * V.s^3) := by gcongr
    _ = _ := by ring

theorem available (e : ExpOk P) (law : Law Pal P c Q V k F A)
    (hs : roomCost k ≤ Pal.len * V.s^3) :
    4 * delta V.s * (((clocks lam d ts).card:ℝ) + Fintype.card (Entry k (dep P V k) F Fp) + 2) ≤ Pal.len := by
  have h0 : 0 < V.s := by linarith [g.vpos]
  have he : 4 * delta V.s * ((oldCap k + budget k + 2) * V.s^3) ≤ Pal.len := by
    rw [delta]
    field_simp
    unfold roomCost at hs
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold delta;positivity)) he
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (count_old g e)
    (law.count.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ g.vpos (by decide)) (by unfold budget;positivity))))
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ g.vpos))

end Schedule
end Wall
end FH.C8
#print axioms FH.C8.Wall.Schedule.available

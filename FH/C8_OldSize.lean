/-
Count every inherited crossing in a shell cell, using the elementary tile test on the core contacts.
-/
import FH.C8_Times
import FH.K_Pl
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


theorem raw_clock {w' : Record} (hon : ∀ b ∈ w'.acts, b.f = f) (half : ∀ b ∈ w'.acts, b.kind = .half)
    (hw : WellFormed W w') (j : ℕ) :
    w'.acts.length ≤ ∑ T ∈ tilesAt j, KP W (raw w' f) T := by
  have hr : raw w' f = w' := by
    simp only [raw,side,List.filter_eq_self.mpr
      (show ∀ b ∈ w'.acts, decide (b.f = f) = true from fun b hb => decide_eq_true (hon b hb))]
  have he : w'.clock.length = w'.acts.length := by
    rw [Record.clock,List.length_map,List.filter_eq_self.mpr]
    exact fun b hb => by simp [half b hb]
  rw [hr,← he]
  exact FH.K.clock_le hw

namespace Schedule
variable (g : Scene Pal P c Q V k hk lam l₀ a₀ ω v d ts)
local notation "rr" => (inherited lam d ts)
local notation "Wo" => (cell Q V k u)
local notation "dd" => (delta V.s)
include g

theorem old_count : (lam.acts.length:ℝ) ≤ 28 * V.s ^ 2 := by
  have hf : Fine P c Q k := ⟨g.near,g.d1,by rw [size,g.same];exact g.fine,g.big⟩
  rw [← g.same]
  exact hf.act g.reg g.smallF

theorem contact_count (hu : u ∈ skin (2^k)) (ht : Touch k u f) (e : ExpOk P) :
    ((old Wo rr).length:ℝ) ≤ V.s^3 := by
  let w₀ := initial Q (coreBox V k hk) lam d
  have hw : Ends Q (coreBox V k hk) lam d w₀ := Sites.init g.toFit
  have h := g.blank_shared hu ht hw
  have t := h.t2 g.toMesh g.hr
  unfold test2 at t
  dsimp only at t
  rw [g.last,(ht.mid g.enough).kp_level g.toMesh h.feet,one_mul] at t
  have hx : V.s ^ (2 + 3 * P.σ) ≤ V.s ^ 3 := by
    have hc : 2 + 3 * P.σ ≤ (3:ℝ) := by linarith [e.s1,e.θpos,e.θγ]
    have he := Real.rpow_le_rpow_of_exponent_le g.vpos hc
    exact by simpa using he
  have hon : ∀ b ∈ (blank Wo rr w₀).acts, b.f = f := by
    rw [blank_acts];exact inside g hu ht
  rw [← blank_acts (W₀:=w₀)]
  exact (Nat.cast_le.mpr (raw_clock hon h.half h.wf (dep P V k))).trans (t.trans hx)

theorem each_count (hu : u ∈ skin (2^k)) (e : ExpOk P) :
    ((old Wo rr).length:ℝ) ≤ 28 * V.s^3 := by
  by_cases h : ∃ f, Touch k u f
  · obtain ⟨f,hf⟩ := h
    refine (contact_count g hu hf e).trans ?_
    have := g.vpos
    nlinarith [show 0 ≤ V.s^3 by positivity]
  rw [outside g hu (not_exists.mp h)]
  refine (Nat.cast_le.mpr (List.length_filter_le _ _)).trans ((old_count g).trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ g.vpos (by decide)) (by norm_num)
end Schedule
end Wall
end FH.C8
#print axioms FH.C8.Wall.Schedule.each_count

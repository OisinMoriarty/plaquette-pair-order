/-
Regular cells inherit the old clock separation, measured at their own reference size. The new slots keep the required distance from both sets of old times.
-/
import FH.C8_Spacing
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


def clocks (lam : Record) (d : CoreDatum) (ts : Fin d.n → ℝ) :=
  (lam.acts.map (·.t)).toFinset ∪ (d.rcd ts).clock.toFinset

def Chosen (Q V : Box) (Pal : Palette) (lam : Record) (d : CoreDatum)
    (ts : Fin d.n → ℝ) (s : Entry k n F Fp → ℝ) :=
  Pick (stdLo Q V Pal) (fun _ => Pal.len) (fun _ => delta V.s) (clocks lam d ts) s

namespace Schedule
variable (g : Scene Pal P c Q V k hk lam l₀ a₀ ω v d ts)
local notation "rr" => (inherited lam d ts)
local notation "Wo" => (cell Q V k u)
local notation "dd" => (delta V.s)
include g

theorem tiny (hs : ((2:ℝ)^k)^3 ≤ size V k) (hc : keep P c ≤ Cm) :
    size V k ^ (-Cm) ≤ dd := by
  have h1 : 1 ≤ size V k := by linarith [g.bs,g.b8]
  rw [Real.rpow_neg (by linarith),delta]
  refine (inv_le_inv₀ (by positivity) (by have := g.vpos;positivity)).mpr ?_
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le h1 ((keep8 P c).trans hc))
  norm_cast
  have hv : V.s = size V k * 2^k := (div_mul_cancel₀ _ (by positivity : (2:ℝ)^k≠0)).symm
  calc
    V.s ^ 6 = size V k ^ 6 * (((2:ℝ)^k)^3)^2 := by
      rw [hv];ring
    _ ≤ size V k ^ 6 * size V k ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs _) (by positivity)
    _ = size V k ^ 8 := by ring

variable (hu : u ∈ skin (2^k))
    (h : Reads Pal P c Q V k A (inherited lam d ts) s L)
    (pick : Chosen Q V Pal lam d ts s)
include hu

theorem outside (ht : ∀ f, ¬ Touch k u f) : old Wo rr = old Wo lam := by
  have H : old Wo (C8.outer d ts) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    exact fun b hb => ht _ (g.toFit.touch_old hu g.hd g.hr.2.2.2.wf hb)
  rw [split_old,H,List.append_nil]

theorem inside (ht : Touch k u f) : ∀ b ∈ old Wo rr, b.f = f := by
  rw [g.contact_only ht]
  exact fun b hb => ht.unique g.enough (g.toFit.touch_old hu g.hd g.hr.2.2.2.wf hb)

include h pick

theorem regular (hs : ((2:ℝ)^k)^3 ≤ size V k) (hc : keep P c ≤ Cm)
    (ht : ∀ f, ¬ Touch k u f) (w : ℝ → Word) :
    Ordinary P Cm Wo (layer Wo rr w L) := by
  have dg : dd ≤ Pal.gap := g.same ▸ g.dg
  have δ₀ : (Wo).s ^ (-Cm) ≤ dd := tiny g hs hc
  have q := outside g hu ht
  constructor
  · intro b hb i hi
    rcases mem_layer.mp hb with hb|hb
    · rw [q] at hb
      exact δ₀.trans (by rw [← g.same]; exact g.plane (mem_skin.mp hu).1 hi b (mem_old.mp hb).1)
    obtain ⟨j,hj⟩ := h.play.fresh.mp hb
    exact (δ₀.trans dg).trans (h.near_plane hu j hj i)
  · refine h.play.each _ ?_ ?_ ?_ _
    · rw [q]
      exact (g.reg.site.filter _).imp fun hab he => (δ₀.trans dg).trans (hab he)
    · intro i a ha b hb _
      rw [q] at hb
      rw [hv_time ha,abs_sub_comm]
      exact δ₀.trans (pick.avoid _ _ (mem_union.mpr (Or.inl
        (List.mem_toFinset.mpr (List.mem_map.mpr ⟨b,(mem_old.mp hb).1,rfl⟩)))))
    · intro i j hij a ha b hb he
      exact (δ₀.trans dg).trans (h.near_site hu hij ha hb he)

theorem timed (hs : ((2:ℝ)^k)^3 ≤ size V k) (hc : keep P c ≤ Cm) (w : ℝ → Word) :
    Timed Pal P V Wo k u (layer Wo rr w L) (d.rcd ts) Cm 6 := by
  refine ⟨fun ht => regular g hu h pick hs hc ht w,fun f hf => ?_⟩
  have ho := inside g hu hf
  exact ⟨h.at_contact hu ho w,h.sep hu ho (g.same ▸ g.dg)
    (fun i t hm => pick.avoid i t (mem_union.mpr (Or.inr (List.mem_toFinset.mpr hm)))) pick.sep w⟩

end Schedule
end Wall
end FH.C8
#print axioms FH.C8.Wall.Schedule.timed


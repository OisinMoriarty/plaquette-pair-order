/-
Uniqueness of the lifted representative of an interior free event. The time may cross either seam.
-/
import FH.P84A_Middle
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

open FH.DT
variable {y y' : Ev}

def eventSite : FreeEvent → Site
  | .move x .. => x
  | .pin x .. => x

def decodeEv (d J : ℕ) (V : Box) (y : Ev) : Ev :=
  (cycleTime J V.t0 y.1,lfE d (corner V) y.2)

def tile (d J : ℕ) (y : Ev) := (cps 2).map (fun o => moveEv d J o y)

theorem reduceEv_id (d J : ℕ) (hJ : 0 < J) (y : Ev) :
    reduceEv d J (reduceEv d J y) = reduceEv d J y := by
  obtain ⟨t,e⟩ := y
  cases e <;> simp [reduceEv,reduceFree,red_red,reduceTime_id (reduceTime_rng hJ t)]

theorem eventSite_in (h : inP V y.1 y.2) : eventSite y.2 ∈ V.sites := by
  obtain ⟨t,e⟩ := y
  cases e with
  | pin x a b => exact h.1 ⟨x,a,b⟩ List.mem_cons_self
  | move x o a b a' b' => exact h.1 ⟨x,a,a'⟩ List.mem_cons_self

theorem decode_valid (p : Place d J V) (h : inP V y.1 y.2) :
    decodeEv d J V (reduceEv d J y) = y := by
  have e := p.time h.2
  have x := eventSite_in h
  have k : lf d (corner V) (redT d (eventSite y.2)) = eventSite y.2 :=
    (lf_eq (p:=corner V) (z:=redT d (eventSite y.2)) (x:=eventSite y.2) p.pos (p.sub.1 x)).mpr
      (red_red _)
  obtain ⟨t,w⟩ := y
  cases w <;> simp only [decodeEv,reduceEv,lfE,reduceFree,e,k,eventSite] at *

theorem decode_unique (p : Place d J V) (h : inP V y.1 y.2) (k : inP V y'.1 y'.2)
    (e : reduceEv d J y = reduceEv d J y') : y = y' := by
  rw [← decode_valid p h,e,decode_valid p k]

theorem move_offset_inj (hd : 0 < d) (hJ : 0 < J) (y : Ev) :
    Function.Injective (fun o : Offset => moveEv d J o y) := by
  intro i k e
  have x := congrArg (fun y : Ev => eventSite y.2) e
  have a (m : Offset) : eventSite (moveEv d J m y).2 = displaced d m (eventSite y.2) := by
    unfold moveEv
    cases y.2 <;> rfl
  dsimp only at x
  rw [a,a] at x
  have t := congrArg Prod.fst e
  have l := congrArg Prod.fst x
  have r := congrArg Prod.snd x
  simp only [moveEv,displaced] at t l r
  have d0 : (d:ℤ) ≠ 0 := by omega
  have j0 : (J:ℝ) ≠ 0 := by positivity
  exact Prod.ext (mul_right_cancel₀ d0 (add_left_cancel l)) (Prod.ext
    (mul_right_cancel₀ d0 (add_left_cancel r))
    (Int.cast_injective (mul_right_cancel₀ j0 (add_left_cancel t))))

theorem tile_contains (p : Place d J V) (h : inP V y.1 y.2) :
    y ∈ tile d J (reduceEv d J y) := by
  have b := covered_shift p.hJ (p.covered ⟨h.2.1.le,h.2.2.le⟩) (reduceTime_rng p.hJ y.1)
    (k:=⌊y.1/J⌋) (epoch_eq J y.1)
  let z : Unit1 := ⟨redT d (eventSite y.2),.e,.e⟩
  have ez : z.x ∈ sites d := red_bx p.pos _
  have xx := PA.mem_dom.mp ez
  obtain ⟨o,ho,t,l⟩ := lift_unit (B:=2) (by norm_num) p.pos (r:=z) (x:=eventSite y.2)
    (by omega) (by norm_num; exact p.sites _ (eventSite_in h)) (red_red _) b
  refine List.mem_map.mpr ⟨o,ho,Prod.ext ?_ ?_⟩
  · change reduceTime J y.1 + o.2.2*J = y.1
    rw [t]
    exact (epoch_eq J y.1).symm
  · change displaced d o (redT d (eventSite y.2)) = eventSite y.2 at l
    obtain ⟨s,w⟩ := y
    cases w <;> simp only [moveEv,moveFree,reduceEv,reduceFree,eventSite] at * <;> rw [l]

theorem tile_restores (p : Place d J V) (h : inP V y.1 y.2) :
    part V (tile d J (reduceEv d J y)) = [y] := by
  have s := (cps2_distinct.map (move_offset_inj p.pos p.hJ (reduceEv d J y))).filter
    (fun z => decide (inP V z.1 z.2))
  refine List.perm_singleton.mp
    ((List.perm_ext_iff_of_nodup s (List.nodup_singleton y)).mpr fun z => ?_)
  rw [List.mem_filter,List.mem_singleton]
  constructor
  · rintro ⟨k,r⟩
    obtain ⟨o,_,rfl⟩ := List.mem_map.mp k
    exact decode_unique p (of_decide_eq_true r) h
      ((move_free_reduce d J p.hJ o _).trans (reduceEv_id d J p.hJ y))
  · rintro rfl
    exact ⟨tile_contains p h,decide_eq_true h⟩

#print axioms reduceEv_id
#print axioms eventSite_in
#print axioms decode_valid
#print axioms decode_unique
#print axioms move_offset_inj
#print axioms tile_contains
#print axioms tile_restores
end FH.P84A

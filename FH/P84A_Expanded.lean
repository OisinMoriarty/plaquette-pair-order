/-
The actual five-copy free list as a list of events on the cover. Projection and reduction commute even for seam moves.
-/
import FH.P84A_Copies
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.QG.SH.MF Classical
open FH.HX.Sh hiding tmE
open FH.R4 hiding Srt
variable {d J : ℕ} {V R : Box} {G A H : FHG.Graph} {rk : FHG.RankRule}
  {L I ℓ : List Ev} {K T U : List Timed} {x : Site} {t : ℝ}

variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}

variable {o : Offset} {y : Ev}

def displaced (d : ℕ) (o : Offset) (x : Site) : Site := (x.1+o.1*d,x.2+o.2.1*d)

def moveFree (d : ℕ) (o : Offset) : FreeEvent → FreeEvent
  | .move x h a b a' b' => .move (displaced d o x) h a b a' b'
  | .pin x a a' => .pin (displaced d o x) a a'

def moveEv (d J : ℕ) (o : Offset) (y : Ev) : Ev :=
  (y.1+o.2.2*J,moveFree d o y.2)

def moveTimed (d J : ℕ) (o : Offset) (p : Timed) : Timed :=
  ⟨p.t+o.2.2*J,p.us.map (shU d o),p.pin⟩

def expanded (d J : ℕ) (L : List Ev) :=
  (cps 2).flatMap fun o => L.map (moveEv d J o)

def freeCopies (d J : ℕ) (T : List Timed) :=
  (cps 2).flatMap fun o => T.map (moveTimed d J o)

theorem cps2_distinct : (cps 2).Nodup := by decide +kernel

theorem move_nbr (d : ℕ) (o : Offset) (x : Site) (b : Bool) :
    nbr (displaced d o x) b = displaced d o (nbr x b) := by
  cases b <;> simp [nbr,displaced] <;> ring

theorem move_tm (d J : ℕ) (o : Offset) (y : Ev) :
    tmE (moveEv d J o y) = moveTimed d J o (tmE y) := by
  obtain ⟨t,u⟩ := y
  cases u <;> simp only [tmE,moveEv,moveTimed,moveFree,FreeEvent.units,FreeEvent.isPin,
    move_nbr,List.map_cons,List.map_nil] <;> rfl

theorem expanded_tm (d J : ℕ) (L : List Ev) :
    (expanded d J L).map tmE = freeCopies d J (L.map tmE) := by
  simp only [expanded,freeCopies,List.map_flatMap,List.map_map,Function.comp_def,move_tm]

theorem move_free_reduce (d J : ℕ) (hJ : 0 < J) (o : Offset) (y : Ev) :
    reduceEv d J (moveEv d J o y) = reduceEv d J y := by
  obtain ⟨t,u⟩ := y
  cases u <;> simp [reduceEv,moveEv,reduceFree,moveFree,displaced,redT,reduceTime_add hJ]

theorem reduced_fixes (g : okT d y.2) (h : 0 ≤ y.1 ∧ y.1 < J) :
    reduceEv d J y = y := by
  obtain ⟨t,u⟩ := y
  change 0 ≤ t ∧ t < J at h
  cases u with
  | move x b a c₀ a' c₁ =>
    have q : x ∈ sites d := g.1
    simp [reduceEv,reduceFree,bx_red q,reduceTime_id h]
  | pin x a a' =>
    have q : x ∈ sites d := g.1
    simp [reduceEv,reduceFree,bx_red q,reduceTime_id h]

theorem rec_halves (d J : ℕ) (G : FHG.Graph) (i : PA.KT d)
    (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (R : Box) :
    FHG.halves R (recordT d J G i ts ev).liftFl = hv R (expanded d J (lst ts ev)) := by
  let l := expanded d J (lst ts ev)
  have k : (recordT d J G i ts ev).liftFl =
      ⟨l.length,fun i => (l.get i).1,fun i => (l.get i).2⟩ := by
    have e : l = (cps 2).flatMap fun o =>
        (List.finRange n).map fun i => moveEv d J o (ts i,ev i) := by
      simp [l,expanded,lst,List.ofFn_eq_map,Function.comp_def]
    rw [e]
    rfl
  rw [k,halves_hv]
  change hv R (List.ofFn l.get) = hv R l
  rw [List.ofFn_get]

theorem Regular.free_separate (g : Regular d J T) (hd : 0 < d) (hJ : 0 < J) :
    Separate (freeCopies d J T) := by
  have e (o : Offset) : Separate (T.map (moveTimed d J o)) :=
    g.change (shU d o) (fun t => t + (o.2.2:ℝ)*J)
      (fun u v h => by simpa only [shU_red] using congrArg (redT d) h)
      (fun _ _ _ _ eq => add_right_cancel eq)
  constructor
  · intro x a ha
    obtain ⟨o,_,hp⟩ := List.mem_flatMap.mp ha
    exact (e o).one x _ hp
  · intro x
    refine List.pairwise_flatMap.mpr ⟨fun o _ => (e o).dst x,?_⟩
    refine cps2_distinct.imp (fun {o o'} ne a ha b hb hr hz eq => ne ?_)
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hb
    obtain ⟨u,hu,hx⟩ := hr
    obtain ⟨v,hv,hy⟩ := hz
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
    exact g.same_offset hd hJ hp hq hr hz (hx.trans hy.symm) eq

#print axioms cps2_distinct
#print axioms move_tm
#print axioms expanded_tm
#print axioms move_free_reduce
#print axioms reduced_fixes
#print axioms rec_halves
#print axioms Regular.free_separate
end FH.P84A

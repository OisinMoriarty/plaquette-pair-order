/-
Finite measurable descriptions of all clocks in a torus record.
The translated event lists need neither distinct times nor valid paths.
-/
import FH.K_Meas
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH K Classical
variable {Z : Type} [MeasurableSpace Z] {n : ℕ} {T : Z → Fin n → ℝ}

abbrev Clock (Z : Type) [MeasurableSpace Z] := {f : Z → ℝ // Measurable f}
abbrev Entry (Z : Type) [MeasurableSpace Z] := Clock Z × List Unit1 × Bool
def stamp (z : Z) (e : Entry Z) : Timed := ⟨e.1.1 z,e.2.1,e.2.2⟩

def TimedFamily (l : Z → List Timed) : Prop :=
  ∃ es : List (Entry Z), ∀ z, l z = es.map (stamp z)

theorem TimedFamily.init (hT : Measurable T) (pres : List Timed)
    (us : Fin n → List Unit1) (p : Fin n → Bool) :
    TimedFamily (fun z => pres ++ List.ofFn fun i => ⟨T z i,us i,p i⟩) := by
  refine ⟨pres.map (fun t => (⟨fun _ => t.t,measurable_const⟩,t.us,t.pin)) ++
    (List.finRange n).map fun i =>
      (⟨fun z => T z i,(measurable_pi_apply i).comp hT⟩,us i,p i),fun z => ?_⟩
  beta_reduce
  rw [List.map_append,List.map_map,List.map_map,List.ofFn_eq_map]
  congr 1
  conv_lhs => rw [← List.map_id pres]
  rfl

theorem TimedFamily.translate {l : Z → List Timed} (hl : TimedFamily l) (d J : ℕ) :
    TimedFamily (fun z => (FHG.cps 3).flatMap fun c =>
      if c.2.2 < -2 ∨ 2 < c.2.2 then [] else
        (l z).map fun a => ⟨a.t + c.2.2 * J,
          (a.us.map (FHG.shU d c)).filter (fun u => decide (FHG.winS d u.x)),a.pin⟩) := by
  obtain ⟨es,he⟩ := hl
  refine ⟨(FHG.cps 3).flatMap (fun c =>
    if c.2.2 < -2 ∨ 2 < c.2.2 then [] else
      es.map fun e =>
        (⟨fun z => e.1.1 z + c.2.2 * J,e.1.2.add_const _⟩,
          (e.2.1.map (FHG.shU d c)).filter (fun u => decide (FHG.winS d u.x)),e.2.2)),fun z => ?_⟩
  beta_reduce
  rw [he,List.map_flatMap]
  refine List.flatMap_congr fun c _ => ?_
  split_ifs
  · rfl
  rw [List.map_map,List.map_map]
  rfl

theorem TimedFamily.symbolic {l : Z → List Timed} (hl : TimedFamily l) :
    ∃ (k : ℕ) (S : Z → Fin k → ℝ) (L : List (ST k)), Measurable S ∧
      ∀ z, l z = L.map (evT (S z)) := by
  obtain ⟨es,he⟩ := hl
  let U := fun z (i : Fin es.length) => (es.get i).1.1 z
  refine ⟨es.length,U,(List.finRange es.length).map (fun i =>
    (.inr i,(es.get i).2)),measurable_pi_lambda _ (fun i => (es.get i).1.2),fun z => ?_⟩
  rw [he,List.map_map]
  conv_lhs => rw [← List.finRange_map_get es,List.map_map]
  rfl

theorem TimedFamily.word {l : Z → List Timed} (hl : TimedFamily l)
    (w : Word) {t : Z → ℝ} (ht : Measurable t) :
    Dm fun z => wordAt w (chron (l z)) (t z) := by
  obtain ⟨k,S,L,hS,e⟩ := hl.symbolic
  simp only [e,chron_map]
  exact word_dm hS ht w (sort_dm hS L)

theorem TimedFamily.potential {l : Z → List Timed} (hl : TimedFamily l)
    {Φ : FHG.MPot} (hΦ : PMeas Φ) (X w m) :
    Measurable fun z => Φ X ⟨w,chron (l z)⟩ m := by
  obtain ⟨k,S,L,hS,e⟩ := hl.symbolic
  simp only [e,chron_map]
  exact pot_meas hΦ X w m hS (sort_dm hS L)

def hist (d J : ℕ) (w : Word) (G : FHG.Graph) (ev : Fin n → FreeEvent)
    (t : Fin n → ℝ) : FHG.THist := ⟨d,J,w,G,⟨n,t,ev⟩⟩

theorem base_family (hT : Measurable T) (d J w G) (ev : Fin n → FreeEvent) :
    TimedFamily fun z => (hist d J w G ev (T z)).base :=
  TimedFamily.init hT ((hist d J w G ev 0).nodes)
    (fun i => (ev i).units) (fun i => (ev i).isPin)

theorem lift_word (hT : Measurable T) (d J w G) (ev : Fin n → FreeEvent)
    {t : Z → ℝ} (ht : Measurable t) :
    Dm fun z => wordAt w (hist d J w G ev (T z)).lift.acts (t z) :=
  ((base_family hT d J w G ev).translate d J).word w ht

def moveBy (d : ℕ) (c : ℤ × ℤ × ℤ) : FreeEvent → FreeEvent
  | .move x hr a b a' b' =>
    .move (x.1+c.1*d,x.2+c.2.1*d) hr a b a' b'
  | .pin x a a' => .pin (x.1+c.1*d,x.2+c.2.1*d) a a'

def listToFree (l : List (ℝ × FreeEvent)) : FreeList :=
  ⟨l.length,fun i => (l.get i).1,fun i => (l.get i).2⟩

theorem from_list (l : List (Clock Z × FreeEvent)) :
    ∃ (k : ℕ) (S : Z → Fin k → ℝ) (e : Fin k → FreeEvent), Measurable S ∧
      ∀ z, listToFree (l.map fun x => (x.1.1 z,x.2)) = ⟨k,S z,e⟩ := by
  refine ⟨l.length,fun z i => (l.get i).1.1 z,fun i => (l.get i).2,
    measurable_pi_lambda _ (fun i => (l.get i).1.2),fun z => ?_⟩
  have cast_free {a b : ℕ} (h : a = b) (x : Fin a → ℝ) (y : Fin a → FreeEvent) :
      (⟨a,x,y⟩ : FreeList) = ⟨b,fun i => x (i.cast h.symm),fun i => y (i.cast h.symm)⟩ := by
    subst b
    rfl
  unfold listToFree
  rw [cast_free (List.length_map _)]
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem lifted_free (hT : Measurable T) (d J w G) (ev : Fin n → FreeEvent) :
    ∃ (k : ℕ) (S : Z → Fin k → ℝ) (e : Fin k → FreeEvent), Measurable S ∧
      ∀ z, (hist d J w G ev (T z)).liftFl = ⟨k,S z,e⟩ := by
  let l : List (Clock Z × FreeEvent) :=
    (FHG.cps 2).flatMap fun c => (List.finRange n).map fun i =>
      (⟨fun z => T z i+c.2.2*J,((measurable_pi_apply i).comp hT).add_const _⟩,
        moveBy d c (ev i))
  obtain ⟨k,S,e,hS,H⟩ := from_list l
  refine ⟨k,S,e,hS,fun z => ?_⟩
  rw [← H]
  unfold l
  simp only [List.map_flatMap,List.map_map]
  rfl

#print axioms lift_word
#print axioms lifted_free
#print axioms TimedFamily.potential
end FH.P84R

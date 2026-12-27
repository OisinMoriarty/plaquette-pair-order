/- Split the free actions on finitely many exterior clock slices into prescribed units. -/
import FH.Inset_Pack
import FH.Weak_Latest
import FH.Lens_Core
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Rim
open Inset
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open FH.RiskH.General Classical
variable {X : Finset ℝ} {t : ℝ} {x : Pl d} {a b c : Ac d}
variable {ω η : HB d J}

def flags (X : Finset ℝ) (c : Nm d) (ts : Fin c.1 → ℝ) (i : Fin c.1) := decide (ts i ∉ X)

def raw (X : Finset ℝ) (w : Hs d) :=
  mkH w.1.2.1 (skt (rows w.1 (flags X w.1 w.2) w.2))

theorem raw_mem (X : Finset ℝ) (w : Hs d) (z : ℝ × Ac d) :
    z ∈ acs (raw X w) ↔ ∃ i, w.2 i = z.1 ∧ z.2 ∈ chunk (w.1.2.2 i) (flags X w.1 w.2 i) := by
  rw [raw,acs_mkH',(skt_pm _).mem_iff,row]
theorem canon (X : Finset ℝ) (ω : HB d J) : Can J (raw X ω.1) := by
  refine can_mk ?_ ?_ ?_ ?_
  · refine List.nodup_flatMap.mpr ⟨fun i _ =>
      List.Nodup.map (fun a b h => congrArg Prod.snd h) (distinct _ _),
      (List.nodup_finRange _).imp fun {i j} hij => ?_⟩
    intro z h1 h2
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h1
    obtain ⟨c,hc,he⟩ := List.mem_map.mp h2
    obtain ⟨ht,rfl⟩ := Prod.mk.inj he
    obtain ⟨u,hu⟩ := nonempty (good (ω.2.gd i) hb)
    exact disjoint (ω:=ω) hij ht.symm hb hc hu hu rfl
  · intro z hz
    obtain ⟨i,hi,_⟩ := (row _ _ _ _).mp hz
    rw [←hi]
    exact ω.2.tm i
  · intro z hz
    obtain ⟨i,_,hi⟩ := (row _ _ _ _).mp hz
    exact good (ω.2.gd i) hi
  · intro z hz z' hz' ne eq u hu w hw e
    obtain ⟨i,hi,h1⟩ := (row _ _ _ _).mp hz
    obtain ⟨j,hj,h2⟩ := (row _ _ _ _).mp hz'
    by_cases h : i = j
    · subst j
      exact ne (Prod.ext eq (joint h1 h2 hu hw e))
    exact disjoint (ω:=ω) h (hi.trans (eq.trans hj.symm)) h1 h2 hu hw e

def rep (X : Finset ℝ) (ω : HB d J) : HB d J := ⟨raw X ω.1,canon X ω⟩

theorem to_rep (X : Finset ℝ) (ω : HB d J) (x : Pl d) :
    Weak.Tags ω.1 (rep X ω).1 x := by
  intro i hi
  obtain ⟨b,hb,e⟩ := from_unit (flags X ω.1.1 ω.1.2 i) hi
  have hh : (ω.1.2 i,b) ∈ acs (rep X ω).1 := (raw_mem _ _ _).mpr ⟨i,rfl,hb⟩
  obtain ⟨j,hj⟩ := mem_acs'.mp hh
  obtain ⟨ht,rfl⟩ := Prod.mk.inj hj
  refine ⟨j,?_,ht,?_⟩
  · unfold R6.At
    rw [e]
    exact hi
  · unfold outL
    rw [e]

theorem of_rep (X : Finset ℝ) (ω : HB d J) (x : Pl d) :
    Weak.Tags (rep X ω).1 ω.1 x := by
  intro i hi
  have hh :
    ((rep X ω).1.2 i,(rep X ω).1.1.2.2 i) ∈ acs (rep X ω).1 := mem_acs'.mpr ⟨i,rfl⟩
  obtain ⟨j,ht,hb⟩ := (raw_mem X ω.1 _).mp hh
  have e := at_unit hb hi
  refine ⟨j,?_,ht,?_⟩
  · unfold R6.At at hi
    rw [e] at hi
    exact hi
  · unfold outL
    rw [e]

theorem letters (X : Finset ℝ) (ω : HB d J) (x : Pl d) (t : ℝ) :
    vl ω.1 x t = vl (rep X ω).1 x t :=
  Weak.tags_vl (to_rep X ω x) (of_rep X ω x) rfl t

theorem old_free {e : EvT d} (h : (t,.inl e) ∈ acs (rep X ω).1) :
    t ∉ X ∧ (t,.inl e) ∈ acs ω.1 := by
  obtain ⟨i,hi,ha⟩ := (raw_mem X ω.1 _).mp h
  change ω.1.2 i = t at hi
  change Sum.inl e ∈ chunk _ _ at ha
  cases v : flags X ω.1.1 ω.1.2 i with
  | false =>
    rw [v] at ha
    obtain ⟨x,_,he⟩ := chunk_false.mp ha
    cases he
  | true =>
    have eq : ω.1.1.2.2 i = .inl e := by simpa [v,chunk,eq_comm] using ha
    unfold flags at v
    rw [decide_eq_true_iff,hi] at v
    exact ⟨v,mem_acs'.mpr ⟨i,Prod.ext hi eq⟩⟩

theorem simple (h : Simple ω.1) : Simple (rep X ω).1 := by
  intro t e f _ _ he hf
  obtain ⟨_,me⟩ := old_free he
  obtain ⟨_,mf⟩ := old_free hf
  exact h t e f trivial trivial me mf

theorem minus (X : Finset ℝ) (ω : HB d J) (x : Pl d) (t : ℝ) :
    vm ω.1 x t = vm (rep X ω).1 x t :=
  Weak.tags_vm (ω:=ω) (ω':=rep X ω) (to_rep X ω x) (of_rep X ω x) rfl t

theorem held (ht : t ∉ X) (ω : HB d J) (a : Ac d) :
    (t,a) ∈ acs ω.1 ↔ (t,a) ∈ acs (rep X ω).1 := by
  change _ ↔ (t,a) ∈ acs (raw X ω.1)
  rw [raw_mem]
  refine ⟨fun h => ?_,fun ⟨i,hi,ha⟩ => ?_⟩
  · obtain ⟨i,hi⟩ := mem_acs'.mp h
    obtain ⟨ht',ha'⟩ := Prod.mk.inj hi
    exact ⟨i,ht',by simp [flags,ht',ht,chunk,ha']⟩
  · change ω.1.2 i = t at hi
    have he : ω.1.1.2.2 i = a := by simpa [flags,hi,ht,chunk,eq_comm] using ha
    exact mem_acs'.mpr ⟨i,Prod.ext hi he⟩

end FH.RiskH.Rim
#print axioms FH.RiskH.Rim.held
#print axioms FH.RiskH.Rim.minus
#print axioms FH.RiskH.Rim.simple

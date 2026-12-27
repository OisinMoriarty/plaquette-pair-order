/-
A representative with all visible actions and all letters unchanged.
When the visible clocks are simple it is globally simple.
-/
import FH.Inset_Pack
import FH.Weak_Latest
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Inset
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open FH.RiskH.General Classical
variable {X Y : Finset (RC d J)} {t : ℝ} {x : Pl d} {a b c : Ac d}
variable {ω η : HB d J}

theorem to_rep (X : Finset (RC d J)) (ω : HB d J) (x : Pl d) :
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

theorem of_rep (X : Finset (RC d J)) (ω : HB d J) (x : Pl d) :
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

theorem keep {u} (hu : u ∈ uo a) (hx : cellR (u.1,t) ∈ X) : seen X t a := by
  cases a with
  | inl e => exact ⟨u,hu,hx⟩
  | inr _ => trivial

theorem visible {u} (hu : u ∈ uo a) (hx : cellR (u.1,t) ∈ X) :
    (t,a) ∈ acs ω.1 ↔ (t,a) ∈ acs (rep X ω).1 := by
  rw [mem_acs',show (rep X ω).1 = raw X ω.1 from rfl,raw_mem]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hi
    exact ⟨i,rfl,by simp [flags,chunk,keep hu hx]⟩
  · rintro ⟨i,hi,ha⟩
    change ω.1.2 i = t at hi
    change a ∈ chunk _ _ at ha
    obtain ⟨w,hw,he⟩ := original ha hu
    have z := keep (X:=X) (t:=ω.1.2 i) hw (by rw [he,hi]; exact hx)
    have eq : a = ω.1.1.2.2 i := by simpa [flags,chunk,z] using ha
    exact ⟨i,Prod.ext hi eq.symm⟩

theorem letters (X : Finset (RC d J)) (ω : HB d J) (x : Pl d) (t : ℝ) :
    vl ω.1 x t = vl (rep X ω).1 x t :=
  Weak.tags_vl (to_rep X ω x) (of_rep X ω x) rfl t

theorem agree (X : Finset (RC d J)) (ω : HB d J) : agB X ω (rep X ω) := by
  refine ⟨fun x t _ _ hx => ⟨letters X ω x t,?_⟩,fun _ _ => rfl⟩
  rintro a ⟨u,hu,rfl⟩
  exact visible hu hx

theorem old_free {e : EvT d} (h : (t,.inl e) ∈ acs (rep X ω).1) :
    Touch X t e ∧ (t,.inl e) ∈ acs ω.1 := by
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
    rw [decide_eq_true_iff,hi,eq] at v
    exact ⟨v,mem_acs'.mpr ⟨i,Prod.ext hi eq⟩⟩

theorem simple (h : On X ω.1) : Simple (rep X ω).1 := by
  intro t e f _ _ he hf
  obtain ⟨te,me⟩ := old_free he
  obtain ⟨tf,mf⟩ := old_free hf
  exact h t e f te tf me mf

theorem weak (h : agB X ω η) : Weak.ag X ω η :=
  ⟨fun x t lo hi hx => ⟨(h.1 x t lo hi hx).1,fun a _ => (h.1 x t lo hi hx).2 a⟩,h.2⟩

end FH.RiskH.Inset
#print axioms FH.RiskH.Inset.agree
#print axioms FH.RiskH.Inset.simple

/-
Cost support for clock replacement. Under simple free clocks its cardinality
is at most twice the number of slices. There is no bound on prescribed units.
-/
import FH.Rim_Trim
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Rim
open General Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X D : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

variable {A : Finset ℝ}

def touched (J : ℕ) [NeZero J] (ω : HB d J) (t : ℝ) : Finset (RC d J) :=
  if h : ∃ e : EvT d, (t,.inl e) ∈ acs ω.1
  then ((uo (.inl (Classical.choose h) : Ac d)).map (fun u => cellR (u.1,t))).toFinset
  else ∅

theorem touched_le (ω : HB d J) (t : ℝ) : (touched J ω t).card ≤ 2 := by
  unfold touched
  split
  · refine le_trans (List.toFinset_card_le _) ?_
    rw [List.length_map]
    generalize Classical.choose _ = e
    obtain ⟨e,he⟩ := e
    cases e <;> simp [uo,FreeEvent.units]
  · simp

def mask (A : Finset ℝ) (ω : HB d J) : Finset (RC d J) :=
  A.biUnion fun t => touched J ω t

theorem mask_le (A : Finset ℝ) (ω : HB d J) : (mask A ω).card ≤ A.card * 2 := by
  refine Finset.card_biUnion_le.trans ?_
  simpa using Finset.sum_le_sum (s:=A) (fun t _ => touched_le ω t)

omit [NeZero d] [NeZero J] in
theorem move_is_free {a : Ac d} (hg : gd a) (f : isMv a = true) : ∃ e, a = .inl e := by
  cases a with
  | inl e => exact ⟨e,rfl⟩
  | inr p =>
    obtain ⟨x,a,a',s,rfl⟩ := hg
    cases f

theorem at_move {t : ℝ} (ht : t ∈ A) (h : Simple ω.1) {a : Ac d}
    (ha : (t,a) ∈ acs ω.1) (f : isMv a = true)
    {x : Pl d} (hx : ∃ u ∈ uo a, u.1 = x) : cellR (x,t) ∈ mask A ω := by
  obtain ⟨u,hu,rfl⟩ := hx
  refine Finset.mem_biUnion.mpr ⟨t,ht,?_⟩
  have hg : gd a := by
    obtain ⟨i,hi⟩ := mem_acs'.mp ha
    rw [← (Prod.mk.inj hi).2]
    exact ω.2.gd i
  obtain ⟨e,rfl⟩ := move_is_free hg f
  · have z : ∃ e : EvT d, (t,.inl e) ∈ acs ω.1 := ⟨e,ha⟩
    rw [touched,dif_pos z,h t (Classical.choose z) e trivial trivial (Classical.choose_spec z) ha,
      List.mem_toFinset]
    exact List.mem_map.mpr ⟨u,hu,rfl⟩

def Quiet (A : Finset ℝ) (ω : HB d J) : Prop :=
  ∀ t ∈ A, ∀ e : EvT d, (t,.inl e) ∉ acs ω.1

theorem quiet (A : Finset ℝ) (ω : HB d J) : Quiet A (rep A ω) :=
  fun _ ht _ he => (old_free he).1 ht

structure Face (Q : Box) (D : Finset (RC d J)) (ω ω' : HB d J) : Prop where
  inside : ∀ t a, inT Q J t → ((t,a) ∈ acs ω.1 ↔ (t,a) ∈ acs ω'.1)
  act : ∀ x : Pl d, ∀ t : ℝ, 0 < t → t < J → cellR (x,t) ∉ D →
    ∀ a : Ac d, isMv a = true → (∃ u ∈ uo a, u.1 = x) →
      ((t,a) ∈ acs ω.1 ↔ (t,a) ∈ acs ω'.1)
  wd : ∀ x : Pl d, ∀ t : ℝ, 0 < t → t < J →
    vl ω.1 x t = vl ω'.1 x t ∧ vm ω.1 x t = vm ω'.1 x t

theorem Face.symm (h : Face Q D ω ω') : Face Q D ω' ω :=
  ⟨fun x t a => (h.inside x t a).symm,
   fun x t a b c f e u => (h.act x t a b c f e u).symm,
   fun x t a b => ⟨(h.wd x t a b).1.symm,(h.wd x t a b).2.symm⟩⟩

theorem Face.compare (h : Face Q D ω ω') (hd : Disjoint X D) : Compare X Set.univ ω ω' :=
  ⟨fun x t a b c => h.act x t a b (Finset.disjoint_left.mp hd c),
    fun x t a b _ _ => h.wd x t a b⟩

theorem Face.words (H : Face Q D ω ω') (hQ : Clear J Q T) (x : Pl d) :
    vl ω.1 x (md J Q.t0) = vl ω'.1 x (md J Q.t0) ∧
    vm ω.1 x (mdR J Q.t1) = vm ω'.1 x (mdR J Q.t1) := by
  have l := md_pos (J:=J) Q.t0
  have u := md_pos (J:=J) Q.t1
  rw [mdR_eq hQ.2.1.ne']
  exact ⟨(H.wd x _ hQ.1.1 l.2).1,(H.wd x _ hQ.2.1 u.2).2⟩

theorem face (h : Simple ω.1) (out : ∀ t ∈ A, ¬ inT Q J t) : Face Q (mask A ω) ω (rep A ω) := by
  refine ⟨fun t a ht => held (X:=A) (fun q => out t q ht) ω a,?_,
    fun x t _ _ => ⟨letters A ω x t,minus A ω x t⟩⟩
  intro x t _ _ hx a f ha
  by_cases ht : t ∈ A
  · refine ⟨fun he => (hx (at_move ht h he f ha)).elim, fun he => ?_⟩
    have hg : gd a := by
      obtain ⟨i,hi⟩ := mem_acs'.mp he
      rw [← (Prod.mk.inj hi).2]
      exact (rep A ω).2.gd i
    obtain ⟨e,rfl⟩ := move_is_free hg f
    exact ((old_free he).1 ht).elim
  · exact held ht ω a

end FH.RiskH.Rim
#print axioms FH.RiskH.Rim.mask_le
#print axioms FH.RiskH.Rim.face

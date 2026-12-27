/-
H.8(a). Keep the primitive witness and its failed-site charge together.
The same visible marks may come from different hidden data. The proof
does not choose the discrepancy from the visible marks alone.
-/
import FH.C86Z_Stages
import FH.PB_Pref

noncomputable section
namespace FH.C86Z
open Classical MeasureTheory FH.W13 FH.C

variable {M : PM} {F₀ : Fam M 0} {T : Type}

abbrev Primitive (F₀ : Fam M 0) := Σ a : F₀.ι, (F₀.lab a).Θ₀

def Active (p : Primitive F₀) : Prop :=
  (F₀.lab p.1).S.Nonempty ∧ ∃ ω G s y, (F₀.lab p.1).f ω G p.2 s y ≠ 0

/-- The PB.Spn data before existential quantification. Active is tested
at some field, allowing zero scalar value at the origin. -/
structure Pack (S : Finset M.Cell) (G : ML M) (I : Finset (Primitive F₀)) : Prop where
  inside : ∀ p ∈ I, (F₀.lab p.1).S ⊆ S
  active : ∀ p ∈ I, Active p
  disjoint : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (F₀.lab p.1).S (F₀.lab q.1).S
  marks : G = I.biUnion fun p => (F₀.lab p.1).marks p.2

def Supports (c : Primitive F₀ → T → ℂ) (S : Finset M.Cell) (G : ML M) (m : T → ℂ) : Prop :=
  ∃ I, Pack S G I ∧ m = ∑ p ∈ I, c p

variable {c : Primitive F₀ → T → ℂ} {S S' : Finset M.Cell} {G : ML M} {m : T → ℂ}

theorem Pack.spn {I : Finset (Primitive F₀)} (h : Pack S G I) : FH.PB.Spn F₀ S G :=
  ⟨I, fun p hp => ⟨h.inside p hp, (h.active p hp).2⟩, h.disjoint, h.marks⟩

theorem Supports.empty (c : Primitive F₀ → T → ℂ) (S : Finset M.Cell) :
    Supports c S ∅ 0 :=
  ⟨∅, ⟨by simp, by simp, by simp, by simp⟩, by simp⟩

theorem Supports.single (c : Primitive F₀ → T → ℂ) {p : Primitive F₀} (hp : Active p) :
    Supports c (F₀.lab p.1).S ((F₀.lab p.1).marks p.2) (c p) := by
  refine ⟨{p}, ⟨?_,?_,?_,?_⟩, by simp⟩
  · simp
  · simpa using hp
  · intro a ha b hb hne
    rw [Finset.mem_singleton] at ha hb
    exact absurd (ha.trans hb.symm) hne
  · rw [Finset.singleton_biUnion]

theorem Supports.mono (h : Supports c S G m) (hs : S ⊆ S') : Supports c S' G m := by
  obtain ⟨I,hi,he⟩ := h
  exact ⟨I, ⟨fun p hp => (hi.inside p hp).trans hs, hi.active, hi.disjoint, hi.marks⟩, he⟩

/-- Combine disjoint true particles. A dummy uses the empty support, so
overlaps of enlarged footprints do not affect the primitive sum. -/
theorem Supports.union {ι : Type*} [Fintype ι] {Y : ι → Finset M.Cell}
    {g : ι → ML M} {z : ι → T → ℂ} (h : ∀ i, Supports c (Y i) (g i) (z i))
    (hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j)) (hs : ∀ i, Y i ⊆ S) :
    Supports c S (Finset.univ.biUnion g) (∑ i, z i) := by
  choose I hI he using h
  have sep {i j : ι} (hij : i ≠ j) {p q : Primitive F₀}
      (hp : p ∈ I i) (hq : q ∈ I j) : Disjoint (F₀.lab p.1).S (F₀.lab q.1).S :=
    Finset.disjoint_of_subset_left ((hI i).inside _ hp)
      (Finset.disjoint_of_subset_right ((hI j).inside _ hq) (hd i j hij))
  have hdis : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint I := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨x,hx⟩ := ((hI i).active p hp).1
    exact Finset.disjoint_left.mp (sep hij hp hq) hx hx
  refine ⟨Finset.univ.biUnion I, ⟨?_,?_,?_,?_⟩, ?_⟩
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact ((hI i).inside p hi).trans (hs i)
  · intro p hp
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (hI i).active p hi
  · intro p hp q hq hne
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hq
    by_cases e : i = j
    · subst j; exact (hI i).disjoint p hi q hj hne
    · exact sep e hi hj
  · ext a
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, (hI _).marks]
    constructor
    · rintro ⟨i,p,hp,ha⟩
      exact ⟨p,⟨i,hp⟩,ha⟩
    · rintro ⟨p,⟨i,hp⟩,ha⟩
      exact ⟨i,p,hp,ha⟩
  · rw [Finset.sum_biUnion hdis]
    exact Finset.sum_congr rfl fun i _ => he i

#print axioms Pack.spn
#print axioms Supports.empty
#print axioms Supports.single
#print axioms Supports.mono
#print axioms Supports.union
end FH.C86Z

/-
Flags first, then the active edge count, then the edge locations outside
the enlarged balls. The last coordinate strictly decreases even on the
failed edge test, which keeps the entire graph.
-/
import FH.P84R_State
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {q : World} {Fa : List FHG.Flag}

def outside (L J : ℕ) (N : Network L J) (R : List FHG.Flag) (ρ : ℝ) :=
  Finset.univ.filter fun i : Fin N.n => Far L J R (N.loc i) (60*ρ)

theorem outside_lt {L J} (N : Network L J) (R : List FHG.Flag) {ρ : ℝ}
    (p : 0 ≤ ρ) (i : Fin N.n) (h : Far L J R (N.loc i) (60*ρ)) (v : ℝ) :
    (outside L J N (fresh (N.loc i) v::R) ρ).card < (outside L J N R ρ).card := by
  have s : outside L J N (fresh (N.loc i) v::R) ρ ⊆ outside L J N R ρ := by
    intro j hj
    have d := Finset.mem_filter.1 hj
    exact Finset.mem_filter.2 ⟨d.1,Far.tail d.2⟩
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset s).2
    ⟨i,Finset.mem_filter.2 ⟨Finset.mem_univ _,h⟩,fun j => ?_⟩)
  exact (Finset.mem_filter.1 j).2 _ List.mem_cons_self (Near.refl _ (by linarith))

namespace State

def score (a : State q) :=
  (a.Fl.length,a.net.n,(outside q.L q.J a.net a.R q.ρ).card)

def Before : State q → State q → Prop :=
  InvImage (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) score

theorem before_wf (q : World) : WellFounded (@Before q) :=
  InvImage.wf _ (WellFounded.prod_lex wellFounded_lt
    (WellFounded.prod_lex wellFounded_lt wellFounded_lt))

theorem fewer_flags {a b : State q} (h : b.Fl.length < a.Fl.length) :
    b.Before a := Prod.Lex.left _ _ h

theorem fewer_edges {a b : State q} (h : b.Fl.length ≤ a.Fl.length)
    (k : b.net.n < a.net.n) : b.Before a := by
  rcases h.eq_or_lt with h|h
  · unfold Before InvImage score
    rw [h]
    exact Prod.Lex.right _ (Prod.Lex.left _ _ k)
  exact fewer_flags h

theorem failed_flag (a : State q) (s : Fa.Sublist a.Fl) {x : V3} {v : ℝ}
    (sp : Far q.L q.J a.R x (30*q.ρ)) (d : Dom q.L q.J x)
    (hi : v ≤ q.ρ) (lo : q.ρ < q.P.K*v) (h : Fa.length < a.Fl.length) :
    (a.add s sp d hi lo).Before a :=
  fewer_flags h

theorem failed_edge (a : State q) (p : 0 ≤ q.ρ) {i : Fin a.net.n} {v : ℝ}
    (h : Far q.L q.J a.R (a.net.loc i) (60*q.ρ))
    (hi : v ≤ q.ρ) (lo : q.ρ < q.P.K*v) :
    (a.add (List.Sublist.refl _) (h.mono (by linarith)) (a.net.dom i) hi lo).Before a :=
  Prod.Lex.right _ (Prod.Lex.right _ (outside_lt a.net a.R p i h v))

def Gathered (a : State q) :=
  ∀ e ∈ a.Fl, ¬ Far q.L q.J a.R e.x (30*q.ρ)

def Terminal (a : State q) :=
  a.Gathered ∧ ∀ i, ¬ Far q.L q.J a.R (a.net.loc i) (60*q.ρ)

theorem trichotomy (a : State q) :
    (∃ e ∈ a.Fl, Far q.L q.J a.R e.x (30*q.ρ)) ∨
    (a.Gathered ∧ ∃ i, Far q.L q.J a.R (a.net.loc i) (60*q.ρ)) ∨
    a.Terminal := by
  by_cases h : a.Gathered
  · by_cases k : ∃ i, Far q.L q.J a.R (a.net.loc i) (60*q.ρ)
    · exact Or.inr (Or.inl ⟨h,k⟩)
    exact Or.inr (Or.inr ⟨h,not_exists.mp k⟩)
  unfold Gathered at h
  push_neg at h
  exact Or.inl h

theorem terminal_zero (a : State q) (h : a.Terminal) (z : a.f = 0) :
    a.amount = q.Z := by
  have l := List.length_eq_zero_iff.mp z
  refine a.bare ?_ ?_ l
  · by_contra j
    refine h.2 ⟨0,Nat.pos_of_ne_zero j⟩ ?_
    simp [Far,l]
  by_contra j
  obtain ⟨e,k⟩ := List.exists_mem_of_ne_nil _ j
  exact h.1 e k (by simp [Far,l])

theorem flag_disjoint (a : State q) (p : a.Gathered) {i : Fin a.net.n}
    (h : Far q.L q.J a.R (a.net.loc i) (60*q.ρ)) {e : FHG.Flag} (he : e ∈ a.Fl) :
    ¬ Near q.L q.J (a.net.loc i) e.x (30*q.ρ) :=
  h.apart (p e he) (by linarith)

#print axioms before_wf
#print axioms failed_flag
#print axioms failed_edge
#print axioms terminal_zero
#print axioms flag_disjoint
end State
end FH.P84R

/-
Estimates for both kinds of particles and transport of their good coefficients.
-/
import FH.CY_Product
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.R5
variable {M : PM} {g g' R T δ E B ε : ℝ} {j n W : ℕ} {y : Fld}
  {U V : Pot M} {F : Fam M g} {F' : Fam M 0} {L : Label M g} {L' : Label M 0}
  {X Y : Finset M.Cell} {Q : M.Cb} {ω : M.Hist} {G : ML M}
variable {D : Domain M} {strict : Bool} {c₀ : ℝ} {m : ℕ}
  {a b : M.Pt} {q : Tr M n} {q' : Tr M m}

variable {U' V' : Pot M} {A : ML M} {e : M.Ext} {i : Fin n}
  {V₁ : PairP D δ y U V}

variable {u : Pass D g δ B R c₀ ε W j y U V F F'}
  {θ : L.Θ} {θ' : L'.Θ}

theorem Twin.right (h : Twin a R q q') : TCl a R q' := by
  obtain ⟨l,e,t⟩ := h
  subst m
  rwa [←eq_of_heq e]

theorem Flags.right {e : L.nF ≃ L'.nF} {s : L.Smp} {s' : L'.Smp}
    (sh : Shape (L:=L) (L':=L') e) (k : Flags (L:=L) (L':=L') e s s') : Slots L' s' := by
  intro i
  have v := (k i).right
  rw [sh.x,sh.r] at v
  exact v

theorem Pair.tight (r : Pair D δ y strict L L') (b : ∀ᵐ θ ∂L.π₀, Bounded L y θ)
    (b' : ∀ᵐ θ ∂L'.π₀, Bounded L' y θ) :
    ∃ (r : L.Θ₀ → L'.Θ₀ → Prop) (e : L.nF ≃ L'.nF), TrC L.π₀ L'.π₀ r ∧ Shape (L:=L) (L':=L') e ∧
    ∀ θ θ', r θ θ' → L.marks θ = L'.marks θ' ∧ ∀ s s', Flags (L:=L) (L':=L') e s s' →
      ∀ ω G, D.good L.S ω G → (strict = true → Only (M:=M) L.S G (L.marks θ)) →
        ‖L.f ω G θ s y‖ ≤ L.A ∧ ‖L'.f ω G θ' s' y‖ ≤ L.A ∧
        ‖L.f ω G θ s y - L'.f ω G θ' s' y‖ ≤ L.A * (L.m * δ) := by
  obtain ⟨a,e,l,k,f⟩ := r.law
  refine ⟨_,e,law_trim l b b',k,fun θ θ' h => ⟨(f _ _ h.1).1,?_⟩⟩
  intro s s' v ω G p t
  exact ⟨h.2.1 _ (v.slots (L:=L) (L':=L')) ω G,(h.2.2 _ (Flags.right k v) ω G).trans_eq r.A.symm,
    (f _ _ h.1).2 s s' v ω G p t⟩

variable (u)

abbrev Pass.left (p : Particle F W) := p.asLabel U F R W c₀
abbrev Pass.right (p : Particle F W) := (u.fam.part W p).asLabel V F' R W c₀

theorem Pass.paired (p : Particle F W) :
    Pair D (fee B δ 16) y p.tru (p.asLabel U F R W c₀) (u.right p) := by
  rcases p with a|a
  · exact (u.fam.lab a).grow (u.frame.grow _)
  exact (u.eligible a.1 a.2).dummyPair a (u.fam.el W a) rfl rfl

theorem Pass.both (p : Particle F W) :
    (∀ᵐ θ ∂(p.asLabel U F R W c₀).π₀, Bounded (p.asLabel U F R W c₀) y θ) ∧
    (∀ᵐ θ ∂(u.right p).π₀, Bounded (u.right p) y θ) := by
  rcases p with a|a
  · exact ⟨(u.side.lab a).norm,(u.ref.lab _).norm⟩
  have h := u.eligible a.1 a.2
  exact ⟨ae_of_all _ fun _ _ _ ω G => by
    change ‖-GA U (F.lab _) R y ω G‖ ≤ _
    rw [norm_neg];exact h.act.ga _ _,
    ae_of_all _ fun _ _ _ ω G => by
    change ‖-GA V (F'.lab _) R y ω G‖ ≤ _
    rw [norm_neg];exact h.act'.ga _ _⟩

#print axioms Pass.paired
end FH.CY

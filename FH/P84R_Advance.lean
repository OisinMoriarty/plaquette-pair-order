/-
Both failure branches with per-test lifts. The old lexicographic order
still decreases on exactly the same physical graph and two flag lists.
-/
import FH.P84R_Stage
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {q : World} {Fa : List FHG.Flag} {e : FHG.Flag}

namespace Stage
def active (a : Stage q) : Prop :=
  ∃ b : Stage q, b.Before a ∧ b.f = a.f+1 ∧ a.amount ≤ 1/8*a.limit + expW q.L*b.amount

theorem stepA (p : Scales q) (a : Stage q) (j : e ∈ a.Fl)
    (sp : Far q.L q.J a.R e.x (30*q.ρ)) (s : Fa.Sublist a.Fl) (w : (e::Fa).Perm a.Fl)
    (h : (a.ctx Fa).Regular e.x q.D q.ρ a.limit) : a.active := by
  have r := a.ok.scale e j
  have lo := p.rlo.trans (mul_le_mul_of_nonneg_left r.1 (Nat.cast_nonneg q.P.K))
  have hi := (mul_le_mul_of_nonneg_left r.2 (Nat.cast_nonneg q.P.K)).trans p.rhi
  obtain ⟨v,_,hv,z,u⟩ := P84T.Arena.clearing_flag p.meas p.k h e rfl
    (a.ok.law e j) (p.rB.trans r.1) p.d lo hi
  have d : Dom q.L q.J e.x := a.ok.dom _ j
  have t : Fa.length < a.Fl.length := by rw [← w.length_eq]; simp
  refine ⟨a.add s sp d hv z,State.failed_flag a.state s sp d hv z t,rfl,?_⟩
  change q.ρ < (q.P.K:ℝ)*v at z
  rw [a.strip w]
  refine u.trans (add_le_add le_rfl ?_)
  rw [a.retain s sp d hv z]
  exact mul_le_mul' (expW_le (p.price _ r.1 r.2)) le_rfl

theorem stepB (p : Scales q) (a : Stage q) (i : Fin a.state.net.n)
    (sp : Far q.L q.J a.R (a.state.net.loc i) (60*q.ρ))
    (h : (a.ctx a.Fl).Regular (a.state.net.loc i) q.D q.ρ a.limit)
    (first : (a.ctx a.Fl).Exit none (a.state.net.loc i) q.D a.limit) : a.active := by
  obtain ⟨v,_,hv,z,u⟩ := P84T.Arena.clearing_edge p.meas p.k h p.d p.base p.hi first
  have nn : 0 ≤ q.ρ := by linarith [p.hi,p.d]
  have sp' := sp.mono (show 30*q.ρ ≤ 60*q.ρ by linarith)
  refine ⟨a.add (List.Sublist.refl _) sp' (a.state.net.dom i) hv z,State.failed_edge a.state nn sp hv z,
    rfl,u.trans (add_le_add le_rfl ?_)⟩
  rw [a.retain (List.Sublist.refl _) sp' (a.state.net.dom i) hv z]
  exact le_mul_of_one_le_left' (expW_zero.symm.trans_le (expW_le (Nat.cast_nonneg _)))

theorem advance (p : Scales q) (a : Stage q)
    (reg : ∀ Fs x, a.state.request Fs x → (a.ctx Fs).Regular x q.D q.ρ a.limit)
    (edge : a.state.Gathered → ∀ i, Far q.L q.J a.R (a.state.net.loc i) (60*q.ρ) →
      (a.ctx a.Fl).Exit none (a.state.net.loc i) q.D a.limit) : a.active ∨ a.state.Terminal := by
  rcases a.state.trichotomy with ⟨e,m,h⟩|⟨g,i,h⟩|t
  · have w := List.perm_cons_erase m
    have s := List.erase_sublist (a:=e) (l:=a.Fl)
    exact Or.inl (stepA p a m h s w.symm (reg _ _ (.inl ⟨s,⟨e,w.symm,rfl⟩,h⟩)))
  · exact Or.inl (stepB p a i h (reg _ _ (.inr ⟨rfl,g,⟨i,rfl⟩,h⟩)) (edge g i h))
  exact Or.inr t

#print axioms stepA
#print axioms stepB
#print axioms advance
end Stage
end FH.P84R

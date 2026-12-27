/-
Step 2, including the failed test price and the transition to well-founded
finite rules. The remaining analytic inputs are localized to admitted
placements (see P84R_Fixed) and to terminal states with a retained test.
-/
import FH.P84R_Order
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {q : World} {Fa : List FHG.Flag} {e : FHG.Flag}

structure Scales (q : World) : Prop where
  meas : K.PMeas q.Φ
  rank : K.RkM q.rk
  k : 2 ≤ (q.P.K:ℝ)
  d : 1024 ≤ q.D
  base : (q.P.B:ℝ) ≤ q.D
  rB : (q.P.B:ℝ) ≤ q.r₀
  rlo : q.D ≤ q.P.K*q.r₀
  rhi : q.P.K*q.rm ≤ q.ρ
  hi : q.D ≤ q.ρ
  price : ∀ r, q.r₀ ≤ r → r ≤ q.rm → r^(3/2:ℝ) ≤ q.L

namespace State

def limit (a : State q) := budget amount f Before a

def active (a : State q) : Prop :=
  ∃ b : State q, b.Before a ∧ b.f = a.f+1 ∧ a.amount ≤ 1/8*a.limit + expW q.L*b.amount

theorem stepA (p : Scales q) (a : State q) (j : e ∈ a.Fl)
    (sp : Far q.L q.J a.R e.x (30*q.ρ)) (s : Fa.Sublist a.Fl) (w : (e::Fa).Perm a.Fl)
    (h : (a.ctx Fa).Regular e.x q.D q.ρ a.limit) : a.active := by
  have r := a.ok.scale e j
  have lo := p.rlo.trans (mul_le_mul_of_nonneg_left r.1 (Nat.cast_nonneg q.P.K))
  have hi := (mul_le_mul_of_nonneg_left r.2 (Nat.cast_nonneg q.P.K)).trans p.rhi
  obtain ⟨v,_,hv,z,u⟩ := Context.clearing_flag p.rank p.meas p.k h e rfl
    (a.ok.law e j) (p.rB.trans r.1) p.d lo hi
  have d : Dom q.L q.J e.x := a.ok.dom _ j
  have t : Fa.length < a.Fl.length := by rw [← w.length_eq]; simp
  refine ⟨a.add s sp d hv z,failed_flag a s sp d hv z t,rfl,?_⟩
  change q.ρ < (q.P.K:ℝ)*v at z
  rw [a.strip w]
  refine u.trans (add_le_add le_rfl ?_)
  rw [a.retain s sp d hv z]
  exact mul_le_mul' (expW_le (p.price _ r.1 r.2)) le_rfl

theorem stepB (p : Scales q) (a : State q) (i : Fin a.net.n)
    (sp : Far q.L q.J a.R (a.net.loc i) (60*q.ρ))
    (h : (a.ctx a.Fl).Regular (a.net.loc i) q.D q.ρ a.limit)
    (first : (a.ctx a.Fl).Exit none (a.net.loc i) q.D a.limit) : a.active := by
  obtain ⟨v,_,hv,z,u⟩ := Context.clearing_edge p.rank p.meas p.k h p.d p.base p.hi first
  have nn : 0 ≤ q.ρ := by linarith [p.hi,p.d]
  have sp' := sp.mono (show 30*q.ρ ≤ 60*q.ρ by linarith)
  refine ⟨a.add (List.Sublist.refl _) sp' (a.net.dom i) hv z,failed_edge a nn sp hv z,
    rfl,u.trans (add_le_add le_rfl ?_)⟩
  rw [a.retain (List.Sublist.refl _) sp' (a.net.dom i) hv z]
  exact le_mul_of_one_le_left' (expW_zero.symm.trans_le (expW_le (Nat.cast_nonneg _)))

def request (a : State q) (Fs : List FHG.Flag) (x : V3) : Prop :=
  (Fs.Sublist a.Fl ∧ (∃ e, (e::Fs).Perm a.Fl ∧ e.x = x) ∧ Far q.L q.J a.R x (30*q.ρ)) ∨
  (Fs = a.Fl ∧ a.Gathered ∧ (∃ i, a.net.loc i = x) ∧ Far q.L q.J a.R x (60*q.ρ))

theorem advance (p : Scales q) (a : State q)
    (reg : ∀ Fs x, a.request Fs x → (a.ctx Fs).Regular x q.D q.ρ a.limit)
    (edge : a.Gathered → ∀ i, Far q.L q.J a.R (a.net.loc i) (60*q.ρ) →
      (a.ctx a.Fl).Exit none (a.net.loc i) q.D a.limit) : a.active ∨ a.Terminal := by
  rcases a.trichotomy with ⟨e,m,h⟩|⟨g,i,h⟩|t
  · have w := List.perm_cons_erase m
    have s := List.erase_sublist (a:=e) (l:=a.Fl)
    exact Or.inl (stepA p a m h s w.symm (reg _ _ (.inl ⟨s,⟨e,w.symm,rfl⟩,h⟩)))
  · exact Or.inl (stepB p a i h (reg _ _ (.inr ⟨rfl,g,⟨i,rfl⟩,h⟩)) (edge g i h))
  exact Or.inr t

#print axioms stepA
#print axioms stepB
#print axioms advance
end State
end FH.P84R

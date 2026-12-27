/-
Reduction to fixed cuts. No uniform supremum bound on the remaining
states, finiteness of the set of placements or continuity of its price
is needed. The torus integral of every state is finite, even when the
auxiliary graph reading its caps does not satisfy GraphOkT.
-/
import FH.P84R_Rules
import FH.P84T_Volume
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical

def World.target (q : World) (Fu : ℕ → ℝ) (T s2 C c0 : ℝ) : Target :=
  ⟨Fu,q.Z,q.P.p,T,s2,C,c0,q.L,q.J⟩

variable {q : World} {G : FHG.Graph} {Fl : List FHG.Flag}
    {Fu : ℕ → ℝ} {T s2 C c0 : ℝ}

def World.finite (q : World) := P84T.Range q.P 0 FHG.Fld.zero q.Φ q.L q.J

theorem World.integral (h : q.finite) (G : FHG.Graph) (v : FHG.THist → ℝ≥0∞)
    (k : ∀ x, v x ≤ 1) : FHG.ZT q.P 0 FHG.Fld.zero q.Φ q.L q.J G v ≠ ⊤ := by
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  exact ne_of_lt ((P84T.Range.sum_bound h G v k).trans_lt ENNReal.ofReal_lt_top)

namespace State

theorem finite (h : q.finite) (a : State q) : a.amount ≠ ⊤ := by
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (World.integral h _ _ ?_)
  exact fun x => (mul_le_of_le_one_right' (Context.test_le _ _ _)).trans (flags_le _ _ _ _ _ _)

def fixed (a : State q) (Fs : List FHG.Flag) (x : V3) (e : Option FHG.Flag) (u : ℝ) : Prop :=
  ∃ s : Set ℝ, s.Countable ∧ ∀ Q : Box, RiskF.Fit x u Q → Q.t0 ∉ s → Q.t1 ∉ s →
    (∃ h, Admitted q.P ⊤ Q (recordAt h (FH.T.pull q.rk) a.net.A Q)) →
    (a.ctx Fs).single e Q ≤ paid u * a.limit

theorem fixed.exit {a : State q} {Fs : List FHG.Flag} {x : V3} {e : Option FHG.Flag}
    {u : ℝ} (h : a.fixed Fs x e u) (hu : 1024 ≤ u) :
    (a.ctx Fs).Exit e x u a.limit := by
  obtain ⟨s,t,y⟩ := h
  exact Context.exit_of_fixed s t hu y

theorem pay {a b : State q} {W : ℝ≥0∞} {u : ℝ}
    (d : b.Before a) (f : b.f = a.f)
    (h : W ≤ paid u * b.amount) : W ≤ paid u * a.limit :=
  h.trans (mul_le_mul_left' (budget_ge _ d f) _)

structure Cuts (q : World) : Prop where
  regular : ∀ (a : State q) Fs x, a.request Fs x → ∀ F : FHG.Flag,
    F.x = x → ∑' ph, F.law ph = 1 → (q.P.B:ℝ) ≤ F.r →
    q.D ≤ q.P.K*F.r → q.P.K*F.r ≤ q.ρ → a.fixed Fs x (some F) (q.P.K*F.r)
  first : ∀ (a : State q), a.Gathered → ∀ i, Far q.L q.J a.R (a.net.loc i) (60*q.ρ) →
    a.fixed a.Fl (a.net.loc i) none q.D

theorem close (p : Scales q) (h : q.finite) (c : Cuts q)
    (terminal : ∀ a : State q, a.Terminal → 1 ≤ a.f →
      (q.target Fu T s2 C c0).terminal a.f a.amount)
    (g : FHGR.U.GraphOkT q.L q.J G) (v : q.live (initial g))
    (k : FHG.FlagsOkT q.r₀ q.rm q.L q.J Fl) :
    Nonempty ((q.target Fu T s2 C c0).states (q.raw G Fl)) := by
  rw [← original g v k]
  refine Target.certify (World.integral h _ (fun _ => 1) (fun _ => le_rfl))
    (finite h) (before_wf q) (f:=f) (a:=root g v k) rfl (fun a => ?_)
  have reg : ∀ Fs x, a.request Fs x → (a.ctx Fs).Regular x q.D q.ρ a.limit := by
    intro Fs x r F l j m lo hi
    exact (c.regular a Fs x r F l j m lo hi).exit (p.d.trans lo)
  rcases advance p a reg (fun b i d => (c.first a b i d).exit p.d) with z|t
  · exact Or.inr (Or.inr z)
  rcases Nat.eq_zero_or_pos a.f with zero|pos
  · exact Or.inl ⟨zero,(terminal_zero a t zero).le⟩
  exact Or.inr (Or.inl ⟨pos,terminal a t pos⟩)

#print axioms World.integral
#print axioms finite
#print axioms fixed.exit
#print axioms pay
#print axioms close
end State
end FH.P84R

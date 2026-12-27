/-
The transition rule with exact per-placement windows. Only single cuts
admitting a record remain, and the terminal price when the retained list
is nonempty. No compatibility hypothesis is imposed on all the windows.
-/
import FH.P84R_Advance
import FH.P84R_Start
import FH.P84R_Account
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {q : World} {G : FHG.Graph} {Fl Fs : List FHG.Flag}
    {Fu : ℕ → ℝ} {T s2 C c0 : ℝ} {x : V3}

namespace Stage

theorem pay {a b : Stage q} {W : ℝ≥0∞} {u : ℝ}
    (d : b.Before a) (f : b.f = a.f)
    (h : W ≤ paid u * b.amount) : W ≤ paid u * a.limit :=
  h.trans (mul_le_mul_left' (budget_ge _ d f) _)

theorem requested {a : Stage q} (t : a.state.request Fs x) : Dom q.L q.J x := by
  rcases t with ⟨_,⟨e,f,rfl⟩,_⟩|⟨_,_,⟨i,rfl⟩,_⟩
  · exact a.ok.dom _ (f.mem_iff.mp List.mem_cons_self)
  exact a.state.net.dom i

def fixed (a : Stage q) (Fs : List FHG.Flag) (x : V3) (e : Option FHG.Flag) (u : ℝ) : Prop :=
  ∀ Q, (a.ctx Fs).Opened x u Q → (a.ctx Fs).single e x u Q ≤ paid u * a.limit

structure Cuts (q : World) : Prop where
  regular : ∀ (a : Stage q) Fs x, a.state.request Fs x → ∀ F : FHG.Flag,
    F.x = x → ∑' ph, F.law ph = 1 → (q.P.B:ℝ) ≤ F.r →
    q.D ≤ q.P.K*F.r → q.P.K*F.r ≤ q.ρ → a.fixed Fs x (some F) (q.P.K*F.r)
  first : ∀ (a : Stage q), a.state.Gathered → ∀ i,
    Far q.L q.J a.R (a.state.net.loc i) (60*q.ρ) →
    a.fixed a.Fl (a.state.net.loc i) none q.D

theorem close [FHGR.U.Item3] (p : Scales q) (h : q.finite) (c : Cuts q)
    (r : q.rk = rank) (lo : 1024 ≤ q.r₀) (hi : 8*q.ρ ≤ q.L) (per : q.L ≤ q.J)
    (terminal : ∀ a : Stage q, a.state.Terminal → 1 ≤ a.f →
      (q.target Fu T s2 C c0).terminal a.f a.amount)
    (g : FHGR.U.GraphOkT q.L q.J G)
    (v : q.live (folded (P84T.initial (FHG.Anchor.ok g))))
    (k : FHG.FlagsOkT q.r₀ q.rm q.L q.J Fl) :
    Nonempty ((q.target Fu T s2 C c0).states (q.raw G Fl)) := by
  have width : ∀ u, u ≤ q.ρ → 8*u ≤ q.L := fun _ b => by linarith
  have small : q.rm ≤ q.ρ := by
    rcases le_or_gt q.rm 0 with m|m
    · linarith [p.d,p.hi]
    nlinarith [p.k,p.rhi]
  obtain ⟨a,z,e⟩ := start r lo (width _ small) per g v k
  rw [← e]
  refine Target.certify (World.integral h _ (fun _ => 1) (fun _ => le_rfl))
    (finite h) (before_wf q) z (fun b => ?_)
  have reg : ∀ Fs x, b.state.request Fs x → (b.ctx Fs).Regular x q.D q.ρ b.limit := by
    intro Fs x t F l j m low high
    exact P84T.Arena.opened_exit (requested t) (p.d.trans low) (width _ high) per
      (c.regular b Fs x t F l j m low high)
  rcases advance p b reg (fun a i d => P84T.Arena.opened_exit
    (b.state.net.dom i) p.d (width _ p.hi) per (c.first b a i d)) with w|t
  · exact Or.inr (Or.inr w)
  rcases Nat.eq_zero_or_pos b.f with zero|pos
  · exact Or.inl ⟨zero,(terminal_zero b t zero).le⟩
  exact Or.inr (Or.inl ⟨pos,terminal b t pos⟩)

theorem terminal {b : ℕ} {δ Cp C₂ c B : ℝ} (a : Stage q)
    {p : Pick q.P q.L q.J (FHGR.ellOf b q.L) q.ρ a.R} (v : Schedule p δ)
    (u : 0 < b) (n : 1 ≤ a.f) (bound : |q.P.p| ≤ Cp)
    (g : 0 ≤ q.P.γ) (d : q.P.γ < 1/2) (e : 0 ≤ q.P.σ) (h : 0 ≤ c)
    (raw : a.amount ≤ v.upper q.free C₂ c B) :
    (q.goal (constant b Cp C₂ B) (gain q.P.K c)).terminal a.f a.amount := by
  have one : 1 ≤ q.L := by have := p.grid.Lpos;omega
  have k : 0 < q.P.K := by
    have l : 256 ≤ q.P.K := by exact_mod_cast p.grid.big
    omega
  have step := aggregate (C₂:=C₂) (B:=B) bound u one p.grid.low k g d e h v.few p.many_indices
  refine ⟨v.free,v.duration,v.count n,v.positive,v.total,v.short,raw.trans (expW_le ?_)⟩
  change (v.free.map q.free).sum + gross q.P (side b q.L) C₂ c B q.L a.R.length
    v.es.length p.indices.card ≤ (v.free.map q.free).sum + q.P.p*(q.L:ℝ)^2*(v.es.length*q.L:ℕ)
      + constant b Cp C₂ B*a.R.length*surface q.L q.P.σ -
      gain q.P.K c * a.R.length * power q.L q.P.γ
  linarith only [step]

#print axioms pay
#print axioms requested
#print axioms close
#print axioms terminal
end Stage
end FH.P84R

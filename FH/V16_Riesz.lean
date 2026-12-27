/- Extended-price E.16 from continuous volume tests and scalar work. -/
import FH.V16_Functional
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}
variable {L : (V → V) → ℝ}

theorem Functional.represent (h : Functional q C L) (hq : E1 q cq Cq) :
    ∃ J, L2v Q J ∧ Probes q J C ∧ ∀ f, Continuous f → ip Q J f = L f := by
  have c : 0 ≤ C := by
    simpa only [h.zero,hq.F0,integral_zero,add_zero] using
      h.probes _ (continuous_const (y:=(0:V)))
  let S : Set ((V → V) × ℝ) := {s | Continuous s.1 ∧ L s.1 = s.2}
  have a := hq.Cpos
  obtain ⟨J,u,r,_⟩ := riesz (S:=S) (U:=Q) (show 0 ≤ C+Cq by positivity)
    ⟨(fun _ => 0,0),continuous_const,h.zero⟩
    (fun _ hs => L2v_cont hs.1)
    (fun s hs t ht y => ⟨(continuous_const.smul hs.1).add ht.1,by
      change L (fun x => y • s.1 x + t.1 x) = y*s.2+t.2
      rw [h.linear _ hs.1 _ ht.1,hs.2,ht.2]⟩)
    (fun s hs => by rw [← hs.2];exact h.bound hq hs.1)
  have e (f) (hf : Continuous f) : ip Q J f = L f := r (f,L f) ⟨hf,rfl⟩
  exact ⟨J,u,fun f hf => by unfold work;rw [e _ hf];linarith [h.probes _ hf],e⟩

theorem Functional.current (h : Functional q C L) (hd : Dat q cq Cq ℓ N σ) (hl : lam ≠ 0)
    (s : ∀ ψ, Strict σ lam ψ → ℓ ψ - L (grad ψ) ≤ D)
    (e : C+D ≤ (Cl q ℓ σ lam).toReal) :
    ∃ J, Current q cq Cq N J ∧ ∀ f, Continuous f → ip Q J f = L f := by
  obtain ⟨J,u,p,b⟩ := h.represent hd.1
  exact ⟨J,of_probes hd hl u p (fun ψ v => by rw [b _ (grad_cont' v.1)]; exact s ψ v) e,b⟩

#print axioms Functional.current
end FHE.V16

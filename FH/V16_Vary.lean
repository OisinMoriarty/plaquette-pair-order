/- Clipping after a compactly supported perturbation. -/
import FH.V16_Budget
import FH.V16_Clamp
open MeasureTheory Filter Topology
open scoped ENNReal Interval ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem perturb (hd : Dat q cq Cq ℓ N σ) (hs : Strict σ lam ψ) (hg : Test Q g) (c : ℝ) :
    ∃ φ, Strict σ lam φ ∧ ℓ φ = ℓ ψ ∧
      ∀ x, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ grad φ x = t • (c • grad g x + grad ψ x) := by
  let r (x : V) := c * g x + ψ x
  have s : Smooth r := (contDiff_const.mul hg.1).add hs.1
  have e : ℓ r = ℓ ψ := by
    have v := sob_smW _ hg.1
    have b := hd.2.1
    unfold r
    rw [b.add _ _ _ _ (v.smul c) hs.Kl.1,b.smul c _ _ v,b.tr g hg,mul_zero,zero_add]
  have eq (x) (hx : x ∈ bdry) : r x = ψ x := by
    have d : x ∉ tsupport g := by
      intro z
      obtain ⟨i,v⟩ := hx.2
      have t := hg.2.2 z i
      rcases v with b|b <;> linarith [t.1,t.2]
    unfold r;rw [image_eq_zero_of_notMem_tsupport d,mul_zero,zero_add]
  obtain ⟨sψ,ε,hε,z⟩ := hs
  obtain ⟨φ,hφ,p,d⟩ := clipped (lam:=lam) hd.2.1 hd.2.2.1 s hε
    (fun x hx => by rw [eq x hx];exact (z x (bdry_cl hx)).1)
    (fun hl x hx => by rw [eq x hx];exact (z x (bdry_cl hx)).2 hl)
  exact ⟨φ,hφ,p.trans e,fun x => by
    have t := d x
    have e' : grad r x = c • grad g x + grad ψ x := funext (grad_lin hg.1 sψ c x)
    rwa [e'] at t⟩

#print axioms perturb
end FHE.V16

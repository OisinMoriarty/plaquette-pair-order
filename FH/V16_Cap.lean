/- Uniform energy control for every positive extended limiting price. -/
import FH.V16_Budget
open MeasureTheory Filter Topology
open scoped ENNReal ContDiff
noncomputable section
namespace FHE.V16
open FHE
variable {q : V → ℝ} {cq Cq N σ C D ε η c d t a b y : ℝ} {lam : ℝ≥0∞}
  {J p r U : V → V} {u v ψ φ g : V → ℝ} {ℓ : (V → ℝ) → ℝ}

theorem Budget.capped (h : Budget q ℓ σ lam J) (hd : Dat q cq Cq ℓ N σ) (hl : lam ≠ 0) :
    price q J ≤ (Cl q ℓ σ lam).toReal := by
  refine le_of_forall_pos_le_add ?_
  intro ε e
  let t := min (kap lam) (ε/(|ℓ one| + 1))
  have o : 0 < t := lt_min (kap_pos hl) (by positivity)
  have z := (le_div_iff₀ (by positivity : 0 < |ℓ one|+1)).mp
    (min_le_right (kap lam) (ε/(|ℓ one|+1)))
  have f : Strict σ lam (fun _ => -t*σ) := by
    refine ⟨contDiff_const,t,o,fun _ _ => ?_⟩
    rw [←mul_assoc,mul_comm σ, mul_assoc,s2 hd.2.2.1,mul_one]
    refine ⟨le_rfl,fun hg => ?_⟩
    have b : t ≤ lam.toReal := by
      have a : t ≤ kap lam := min_le_left ..
      rwa [kap,if_neg hg] at a
    linarith
  have a := h.strict _ f
  have b : ℓ (fun _ => -t*σ) = -t * |ℓ one| := by
    rw [hd.2.1.const Sob_proof,mul_assoc,hd.2.2.2]
  have v : ip Q J (grad fun _ => -t*σ) = 0 := by simp [ip,grad,dot]
  rw [b,v] at a
  change t*(|ℓ one|+1) ≤ ε at z
  linarith

theorem Budget.bound (h : Budget q ℓ σ lam J) (hd : Dat q cq Cq ℓ N σ) (hl : lam ≠ 0) :
    en Q J ≤ Cq / cq * CP^2 * N^2 := by
  have z := E_15_1_of Sob_proof E_11_proof E_15_3_proof
  have e := (z q cq Cq ℓ N σ hd).1 lam
  have a := hd.1.Cpos
  have b := hd.1.pos
  have v := (h.capped hd hl).trans (ENNReal.toReal_le_of_le_ofReal (by positivity) e)
  refine (en_price hd.1 h.energy).trans ?_
  refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ 4*Cq)).trans_eq ?_
  field_simp

#print axioms Budget.bound
end FHE.V16

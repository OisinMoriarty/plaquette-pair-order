/-
FH.E9_Action. Integral quadratic estimates and the midpoint inequality.
-/
import FH.E9_Properties
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

def action (U : Set V) (F : V → ℝ) (P : V → V) := ∫ x in U, F (P x)

theorem evaluate (h : E1 F c C) (hp : L2v U P) :
    IntegrableOn (fun x => F (P x)) U := by
  refine Integrable.mono' (hp.isq.const_mul C) (h.cont.measurable.comp hp.1).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_nonneg (h.nn _)] using
    (show |F (P x)| ≤ C*sq (P x) by rw [abs_of_nonneg (h.nn _)];exact h.hi _)

theorem limits (h : E1 F c C) (hp : L2v U P) :
    c*en U P ≤ action U F P ∧ action U F P ≤ C*en U P := by
  unfold en action
  rw [← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono (hp.isq.const_mul _) (evaluate h hp) (fun _ => h.lo _),
    integral_mono (evaluate h hp) (hp.isq.const_mul _) (fun _ => h.hi _)⟩

namespace Law
variable (h : Law C F A t L)
include h

theorem apply₂ (hp : L2v U P) : L2v U (fun x => A (P x)) := by
  have m := h.continuous.measurable.comp hp.1
  refine L2v.of_int m (Integrable.mono' (hp.isq.const_mul ((4*C)^2))
    (msq m).aestronglyMeasurable (Eventually.of_forall fun x => ?_))
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nn _)]
  exact h.size _

theorem mid_action (hp : L2v U P) (hg : L2v U G) :
    action U F (fun x => (1/2:ℝ) • P x + (1/2:ℝ) • G x) +
      (t/4)*en U (fun x => P x - G x) ≤ (action U F P+action U F G)/2 := by
  have hmid := (hp.smul (1/2)).add (hg.smul (1/2))
  unfold action en
  rw [←integral_const_mul,←integral_add (evaluate h.data hmid)
    ((hp.sub hg).isq.const_mul _),←integral_add (evaluate h.data hp) (evaluate h.data hg),
    ←integral_div]
  exact integral_mono ((evaluate h.data hmid).add ((hp.sub hg).isq.const_mul _))
    (((evaluate h.data hp).add (evaluate h.data hg)).div_const _)
    (fun x => h.midpoint (P x) (G x))

theorem bounds (hp : L2v U P) (hg : L2v U G) :
    let e := ip U (fun x => A (P x)) (fun x => G x - P x)
    action U F P + e ≤ action U F G ∧
    action U F G ≤ action U F P + e + (L+1)*en U (fun x => G x - P x) := by
  have a := evaluate h.data hp
  have b := evaluate h.data hg
  have g := (h.apply₂ hp).dot (hg.sub hp)
  have c : IntegrableOn (fun x => F (P x) + dot (A (P x)) (G x-P x)) U := a.add g
  have z := (hg.sub hp).isq.const_mul (L+1)
  dsimp only [ip,action,en]
  rw [←integral_add a g,←integral_const_mul,←integral_add c z]
  exact ⟨integral_mono c b (fun x => h.sub (P x) (G x)),
    integral_mono b (c.add z) (fun x => h.upper (P x) (G x))⟩

end Law
#print axioms Law.mid_action
#print axioms Law.bounds
end FHE.Interior

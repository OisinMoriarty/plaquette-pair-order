/-
FH.E9_Transfer. Transfer local energy from the regularized gradient to the given dual field.
-/
import FH.E9_Gap
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

def defect (U : Set V) (q : V → ℝ) (t : ℝ) (P J G : V → V) :=
  ∫ x in U, gap q t (P x) (J x) (G x)

theorem direct (hq : E1 q 1 ω) (ht : 0 < t) (hl : t ≤ 1) (hp : L2v U P) :
    action U (energy q t⁻¹ t) P ≤ action U q P + t*en U P := by
  unfold action en
  rw [← integral_const_mul,← integral_add (evaluate hq hp) (hp.isq.const_mul _)]
  exact integral_mono (evaluate (envelope hq ((one_le_inv₀ ht).mpr hl) ht hl).data hp)
    ((evaluate hq hp).add (hp.isq.const_mul _)) (fun x => gap_cost hq ht (P x))

theorem compare (hq : E1 q 1 ω) (ht : 0 < t) (hl : t ≤ 1)
    (hp : L2v U P) (hj : L2v U J) (hg : L2v U G) (he : ip U J G = ip U J P)
    (hm : action U (energy q t⁻¹ t) G ≤ action U (energy q t⁻¹ t) P) :
    defect U q t P J G ≤ t*(en U P + en U J) := by
  have b := evaluate (envelope hq ((one_le_inv₀ ht).mpr hl) ht hl).data hg
  have h₁ : IntegrableOn (fun x => energy q t⁻¹ t (G x)+t*sq (J x)) U :=
    b.add (hj.isq.const_mul _)
  have h₂ : IntegrableOn (fun x => energy q t⁻¹ t (G x)+t*sq (J x)-q (P x)) U :=
    h₁.sub (evaluate hq hp)
  have z := ip_sub hj hg hp
  rw [he,sub_self] at z
  have y := hm.trans (direct hq ht hl hp)
  unfold defect gap
  rw [integral_sub h₂ (hj.dot (hg.sub hp)),integral_sub h₁ (evaluate hq hp),
    integral_add b (hj.isq.const_mul _),integral_const_mul]
  unfold ip at z
  unfold action at y
  unfold en at y ⊢
  linarith only [z,y]

theorem local_gain (hq : E1 q 1 ω) (ht : 0 < t) (hl : t ≤ 1)
    (hp : L2v U P) (hj : L2v U J) (hg : L2v U G)
    (ha : ∀ᵐ x ∂volume.restrict U, Sub q (P x) (J x)) (hw : W ⊆ U) :
    en W J ≤ 8*ω*defect U q t P J G + 64*ω^2*en W G := by
  have hint := gap_int hq ht hl hp hj hg
  have d : defect W q t P J G ≤ defect U q t P J G :=
    setIntegral_mono_set hint (ha.mono fun _ h => gap_nonneg ht h _) hw.eventuallyLE
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left d
    (by have := hq.Cpos; positivity : 0 ≤ 8*ω)) le_rfl)
  unfold defect en
  have b := (hint.mono_set hw).const_mul (8*ω)
  have k := (hg.isq.mono_set hw).const_mul (64*ω^2)
  rw [←integral_const_mul,←integral_const_mul,←integral_add b k]
  exact integral_mono_ae (hj.isq.mono_set hw) (b.add k)
    ((ae_restrict_of_ae_restrict_of_subset hw ha).mono fun _ h => gap_size hq ht hl h _)

#print axioms compare
#print axioms local_gain
end FHE.Interior

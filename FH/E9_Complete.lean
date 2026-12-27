/-
FH.E9_Complete. L² completeness and closedness of weak gradients on an arbitrary region.
-/
import FH.E9_Space
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}

lemma scalarL {w : V → ℝ} (hw : L2s U w) : L2v U fun x => w x • (Pi.single 0 1 : V) := by
  refine ⟨hw.1.smul_const _, lt_of_eq_of_lt (lintegral_congr fun x => ?_) hw.2⟩
  congr 1; simp [sq, Fin.sum_univ_three]
lemma scalarEn (w : V → ℝ) : en U (fun x => w x • (Pi.single 0 1 : V)) = ∫ x in U, w x ^ 2 := by unfold en; congr 1; funext x; simp [sq, Fin.sum_univ_three]
theorem scalar_complete {F : ℕ → V → ℝ} (hF : ∀ n, L2s U (F n)) (hc : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, Real.sqrt (∫ x in U, (F n x - F m x) ^ 2) ≤ ε) :
    ∃ G, L2s U G ∧ ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (∫ x in U, (F n x - G x) ^ 2) ≤ ε := by
  obtain ⟨G, LG, hG⟩ := L2_complete (fun n => scalarL (hF n)) (fun ε hε => by
    obtain ⟨N, hN⟩ := hc ε hε
    refine ⟨N, fun n hn m hm => ?_⟩
    simp only [← sub_smul]; rw [scalarEn]; exact hN n hn m hm)
  refine ⟨fun x => G x 0, LG.comp 0, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hG ε hε
  refine ⟨N, fun n hn => le_trans (Real.sqrt_le_sqrt ?_) (hN n hn)⟩
  refine integral_mono ((hF n).add ((LG.comp 0).smul (-1)) |> fun h => by simpa [sub_eq_add_neg] using h.isq) ((scalarL (hF n)).sub LG).isq fun x => ?_
  have := Finset.single_le_sum (f := fun i => ((F n x • (Pi.single 0 1 : V) - G x) i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0)
  simpa using this
/-- `H¹(U)` is closed -/
lemma closed_pair {u : ℕ → V → ℝ} {p : ℕ → V → V} (h : ∀ n, W12 U (u n) (p n)) {w : V → ℝ} {P : V → V} (hw : L2s U w) (hP : L2v U P)
    (c1 : ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (∫ x in U, (u n x - w x) ^ 2) ≤ ε) (c2 : ∀ ε > 0, ∃ N, ∀ n ≥ N, Real.sqrt (en U fun x => p n x - P x) ≤ ε) : W12 U w P := by
  refine ⟨hw, hP, fun η hη i => ?_⟩
  have g1 := hη.gr₂.comp i; have g2 := hη.fun₂
  rw [← sub_eq_zero, sub_neg_eq_add]
  refine abs_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (abs_nonneg _))
  set A := Real.sqrt (∫ x in U, grad η x i ^ 2) with hA; set B := Real.sqrt (∫ x in U, η x ^ 2) with hB
  have A0 : 0 ≤ A := Real.sqrt_nonneg _; have B0 : 0 ≤ B := Real.sqrt_nonneg _
  obtain ⟨N, hN⟩ := c1 (ε / (A + B + 1)) (by positivity)
  obtain ⟨N', hN'⟩ := c2 (ε / (A + B + 1)) (by positivity)
  set n := max N N'
  have a := hN n (le_max_left _ _); have b := hN' n (le_max_right _ _)
  have ls : L2s U fun x => u n x - w x := by simpa [sub_eq_add_neg] using (h n).fn.add (hw.smul (-1))
  have lv := ((h n).gr.sub hP)
  have x1 := css_u ls g1; have x2 := css_u (lv.comp i) g2
  have e1 : ∫ x in U, (u n x - w x) * grad η x i = (∫ x in U, u n x * grad η x i) - ∫ x in U, w x * grad η x i := by simp only [sub_mul]; exact integral_sub ((h n).fn.pair g1) (hw.pair g1)
  have e2 : ∫ x in U, (p n x - P x) i * η x = (∫ x in U, p n x i * η x) - ∫ x in U, P x i * η x := by simp only [Pi.sub_apply, sub_mul]; exact integral_sub (((h n).gr.comp i).pair g2) ((hP.comp i).pair g2)
  have b' : Real.sqrt (∫ x in U, (p n x - P x) i ^ 2) ≤ ε / (A + B + 1) := le_trans (Real.sqrt_le_sqrt (integral_mono (lv.comp i).isq lv.isq fun x =>
    Finset.single_le_sum (f := fun i => ((p n x - P x) i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))) b
  rw [e1] at x1; rw [e2] at x2
  have hw := (h n).weak η hη i
  have x1' := x1.trans (mul_le_mul_of_nonneg_right a A0)
  have x2' := x2.trans (mul_le_mul_of_nonneg_right b' B0)
  have fin : ε / (A + B + 1) * A + ε / (A + B + 1) * B ≤ ε := by
    rw [← mul_add]
    calc _ ≤ ε / (A + B + 1) * (A + B + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = ε := by field_simp
  rw [abs_le] at x1' x2' ⊢
  constructor <;> linarith [x1'.1, x1'.2, x2'.1, x2'.2]
#print axioms scalar_complete
#print axioms closed_pair
end FHE.Interior

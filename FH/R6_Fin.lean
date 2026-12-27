/-
FH.R6_Fin: **the kernels `μ^Q_G(· | e)` of `pmC` are finite measures** (`kerC_fin`), for every record and mark list (no balance needed; the bound depends on both). With `kerC_meas` they are s-finite kernels. No axioms, no `sorry`.
-/
import FH.R6_KerM
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J] (P : Params) (g : ℝ)
def Mx (a : Ac d) : ℝ := max 1 |am P g a|
lemma Mx1 (a : Ac d) : 1 ≤ Mx P g a := le_max_left _ _
def Bm (d : ℕ) [NeZero d] : ℝ := 1 + ∑ e : EvT d, Mx P g (Sum.inl e)
lemma Bm_ge (e : EvT d) : Mx P g (Sum.inl e) ≤ Bm P g d := by
  have h := Finset.single_le_sum (f := fun e : EvT d => Mx P g (Sum.inl e)) (fun i _ => zero_le_one.trans (Mx1 P g _)) (Finset.mem_univ e)
  unfold Bm; dsimp only at h; linarith
lemma Bm1 : 1 ≤ Bm P g d := by
  unfold Bm; have : 0 ≤ ∑ e : EvT d, Mx P g (Sum.inl e) := Finset.sum_nonneg fun i _ => zero_le_one.trans (Mx1 P g _)
  linarith
def Lx (l : List (ℝ × Ac d)) : ℝ := (l.map fun a => Mx P g a.2).prod
lemma Lx0 (l : List (ℝ × Ac d)) : 0 ≤ Lx P g l := by
  unfold Lx
  induction l with
  | nil => simp
  | cons a l ih => rw [List.map_cons, List.prod_cons]; exact mul_nonneg (zero_le_one.trans (Mx1 P g _)) ih
theorem Din_le (Q : Box) (hl : Q.len < J) (G : Finset (MkB d J)) (e : ExB d J) (c : Lin Q J d) (t : Fin c.1.1 → ℝ) :
    Din P g Q J (glu Q G e c t) ≤ er (Bm P g d ^ c.1.1 * (Lx P g (acs e.2.2.1) * Lx P g (unB G) * Real.exp (|P.τ * P.μ| * (2 * (bs Q d).card * Q.len)))) := by
  classical
  unfold Din
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∏ i, (if inA Q J ((glu Q G e c t).2 i, (glu Q G e c t).1.2.2 i) then am P g ((glu Q G e c t).1.2.2 i) else 1) ≤ Bm P g d ^ c.1.1 * (Lx P g (acs e.2.2.1) * Lx P g (unB G)) := by
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    refine (Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => (?_ : _ ≤ Mx P g ((glu Q G e c t).1.2.2 i))).trans ?_
    · split_ifs
      · exact le_max_right _ _
      · rw [abs_one]; exact Mx1 P g _
    · refine (le_of_eq (pr_acs (glu Q G e c t) fun a => Mx P g a.2)).trans ?_
      rw [((acs_glu Q G e c t).map _).prod_eq, List.map_append, List.map_append, List.prod_append, List.prod_append, List.map_ofFn, List.prod_ofFn]
      have : ∏ i, ((fun a : ℝ × Ac d => Mx P g a.2) ∘ fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d))) i ≤ Bm P g d ^ c.1.1 := by
        refine (Finset.prod_le_prod (fun i _ => zero_le_one.trans (Mx1 P g _)) fun i _ => Bm_ge P g (c.1.2.2 i)).trans (le_of_eq ?_)
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      show Lx P g (acs e.2.2.1) * _ * Lx P g (unB G) ≤ _
      have a := Lx0 P g (acs e.2.2.1); have b := Lx0 P g (unB G)
      calc _ ≤ Lx P g (acs e.2.2.1) * Bm P g d ^ c.1.1 * Lx P g (unB G) := by gcongr
        _ = _ := by ring
  have h2 := ocR_bd Q hl (glu Q G e c t)
  have h3 : P.τ * P.μ * ocR J (glu Q G e c t) (fun x t => inS Q x ∧ inT Q J t) ≤ |P.τ * P.μ| * (2 * (bs Q d).card * Q.len) :=
    (mul_le_mul_of_nonneg_right (le_abs_self _) h2.1).trans (mul_le_mul_of_nonneg_left h2.2 (abs_nonneg _))
  rw [← mul_assoc]
  exact mul_le_mul h1 (Real.exp_le_exp.2 h3) (Real.exp_pos _).le (mul_nonneg (pow_nonneg (zero_le_one.trans (Bm1 P g)) _) (mul_nonneg (Lx0 P g _) (Lx0 P g _)))
theorem kerC_fin (Q : Box) (hl : Q.len < J) (G : Finset (MkB d J)) (e : ExB d J) : IsFiniteMeasure (kerC P g Q G e) := by
  classical
  refine ⟨?_⟩
  have e1 : kerC P g Q G e Set.univ = ∫⁻ ω : HB d J, (fun _ => 1 : Hs d → ℝ≥0∞) ω.1 ∂kerC P g Q G e := by simp
  rw [e1, ker_lint P g Q G e measurable_const]
  split_ifs with hR
  swap; · exact ENNReal.zero_lt_top
  set K := Lx P g (acs e.2.2.1) * Lx P g (unB G) * Real.exp (|P.τ * P.μ| * (2 * (bs Q d).card * Q.len)) with hK
  have K0 : 0 ≤ K := mul_nonneg (mul_nonneg (Lx0 P g _) (Lx0 P g _)) (Real.exp_pos _).le
  have B1 := Bm1 (d := d) P g
  have B0 : 0 ≤ Bm P g d := zero_le_one.trans B1
  have l0 := Q.hlen
  have b1 : ∀ c : Lin Q J d, ∫⁻ t in Ti Q J c.1.1, Kf P g Q (fun _ => 1) e (glu Q G e c t) ≤ (fun n : ℕ => er (Bm P g d ^ n * K) * er (Q.len ^ n / n.factorial)) c.1.1 := fun c => by
    refine (lintegral_mono (g := fun _ => er (Bm P g d ^ c.1.1 * K)) fun t => ?_).trans ?_
    · unfold Kf; split_ifs
      · rw [mul_one]; exact Din_le P g Q hl G e c t
      · exact zero_le _
    · rw [lintegral_const, Measure.restrict_apply_univ]; exact mul_le_mul_left' (simp_vol Q hl _) _
  refine ((ENNReal.tsum_le_tsum b1).trans (Lin_sum (d := d) (J := J) Q (fun n : ℕ => er (Bm P g d ^ n * K) * er (Q.len ^ n / n.factorial)))).trans_lt ?_
  have term : ∀ n : ℕ, ((4 ^ (bs Q d).card * (528 * (bs Q d).card) ^ n : ℕ) : ℝ≥0∞) * (er (Bm P g d ^ n * K) * er (Q.len ^ n / n.factorial)) = er (4 ^ (bs Q d).card * K) * er ((528 * (bs Q d).card * Bm P g d * Q.len) ^ n / n.factorial) := fun n => by
    show _ * (ENNReal.ofReal _ * ENNReal.ofReal _) = ENNReal.ofReal _ * ENNReal.ofReal _
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; push_cast
    rw [mul_pow (528 * ((bs Q d).card : ℝ) * Bm P g d) Q.len n, mul_pow (528 * ((bs Q d).card : ℝ)) (Bm P g d) n]; ring
  rw [tsum_congr term, ENNReal.tsum_mul_left, exp_sum _ (by positivity)]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
end FH.R6
#print axioms FH.R6.kerC_fin

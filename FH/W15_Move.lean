/-
FH.W15_Move. Transport of the exact jet: `mv S τ Z`, the source in rescaled time (unit `τ`) and after a trace preserving
unital *-homomorphism `S` of the matrices, has the same exact jet (`zex_mv`). No axioms, no `sorry`.
-/
import FH.W15_Final
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.W16
noncomputable section
namespace FH.W15
open Classical Pointwise FH.V84T FH.V84Z FH.C FH.C86Z FH.W13 FH.W14
variable {n k : Type} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k] {T X E : Type} [Fintype T] [Fintype X] [Fintype E]

/-- unital homomorphism that keeps adjoints and traces -/
structure Tr (S : Matrix n n ℂ →ₐ[ℂ] Matrix k k ℂ) : Prop where
  st : ∀ A, S Aᴴ = (S A)ᴴ
  tr : ∀ A, (S A).trace = A.trace

/-- the source in the new time `r`, old time `τ r` -/
def mv (S : Matrix n n ℂ →ₐ[ℂ] Matrix k k ℂ) (τ : ℝ) (Z : Src n T X E) (β' : ℝ) (s' : T → ℝ) : Src k T X E where
  β := β'
  Y := (τ : ℂ) • S Z.Y
  N x := S (Z.N x)
  s := s'
  O r e := (τ : ℂ) • S (Z.O (τ * r) e)

theorem lord_smul {m : ℕ} (β : ℝ) (Y : Matrix n n ℂ) (c : Fin m → ℂ) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) :
    lord β Y (fun i => c i • A i) t = (∏ i, c i) * lord β Y A t := by
  have h := lord_expand (Y := Y) (κ := Unit) β (fun i _ => c i) (fun i _ => A i) t
  simpa using h

section ex
attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] FH.AR.nrg FH.AR.nal FH.AR.nalR FH.AR.cpl
theorem S_gexp {S : Matrix n n ℂ →ₐ[ℂ] Matrix k k ℂ} (hS : Tr S) {Y : Matrix n n ℂ} (hY : Herm Y) (τ t : ℝ) (hY' : Herm ((τ : ℂ) • S Y)) :
    S (gexp (τ * t) Y) = gexp t ((τ : ℂ) • S Y) := by
  rw [gexp_U hY, gexp_U hY']
  let L : Matrix n n ℂ →L[ℝ] Matrix k k ℂ := LinearMap.toContinuousLinearMap (S.toLinearMap.restrictScalars ℝ)
  have h1 := (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) ((τ * t) • (-Y))).mapL L
  have h2 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • (-((τ : ℂ) • S Y)))
  refine h1.unique (h2.congr_fun fun m => ?_)
  rw [NormedSpace.expSeries_apply_eq, NormedSpace.expSeries_apply_eq, map_smul]
  congr 1
  show S (((τ * t) • (-Y)) ^ m) = _
  rw [map_pow]
  congr 1
  have e : S ((τ * t) • (-Y)) = (τ * t) • S (-Y) := (S.toLinearMap.restrictScalars ℝ).map_smul (τ * t) (-Y)
  rw [e, map_neg, smul_neg, smul_neg, mul_comm τ t, MulAction.mul_smul]
  rfl
end ex

theorem herm_mv {S : Matrix n n ℂ →ₐ[ℂ] Matrix k k ℂ} (hS : Tr S) {Y : Matrix n n ℂ} (hY : Herm Y) (τ : ℝ) : Herm ((τ : ℂ) • S Y) := by
  have h : Yᴴ = Y := hY
  show ((τ : ℂ) • S Y)ᴴ = _
  rw [conjTranspose_smul, ← hS.st, h]; simp

theorem lord_mv {S : Matrix n n ℂ →ₐ[ℂ] Matrix k k ℂ} (hS : Tr S) {Y : Matrix n n ℂ} (hY : Herm Y) {τ : ℝ} (h0 : 0 < τ) (β : ℝ) {m : ℕ} (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) :
    lord β ((τ : ℂ) • S Y) (fun i => S (A i)) t = lord (τ * β) Y A fun i => τ * t i := by
  have hY' := herm_mv hS hY τ
  have sm : StrictMono (key (fun i => τ * t i) ∘ srt t) := fun i j hij => by
    have h := srt_mono t hij
    simp only [Function.comp_apply, key_lt] at h ⊢
    rcases h with h | h
    · exact Or.inl (mul_lt_mul_of_pos_left h h0)
    · exact Or.inr ⟨by rw [h.1], h.2⟩
  rw [lord_eq (τ * β) Y A (srt t) sm, lord]
  unfold word tr
  rw [← hS.tr, map_mul, S_gexp hS hY τ β hY']
  congr 2
  unfold prodz
  rw [map_list_prod, List.map_map]
  congr 1
  rw [List.map_ofFn, List.map_ofFn]
  congr 1; funext i
  simp only [Function.comp_apply, hz, map_mul]
  rw [← S_gexp hS hY τ _ hY', ← S_gexp hS hY τ _ hY', mul_neg]

theorem mv_ok {S : Matrix n n ℂ →ₐ[ℂ] Matrix k k ℂ} (hS : Tr S) {Z : Src n T X E} (hZ : Z.Ok) {τ β' : ℝ} (h0 : 0 < τ) (hβ : Z.β = τ * β') {s' : T → ℝ} (hs : ∀ t, Z.s t = τ * s' t) :
    (mv S τ Z β' s').Ok := by
  refine ⟨?_, herm_mv hS hZ.herm τ, fun t => ?_, fun e i j => ?_⟩
  · have := hZ.pos; rw [hβ] at this; exact (mul_pos_iff_of_pos_left h0).1 this
  · have h := hZ.samp t
    rw [hs, hβ] at h
    exact ⟨(mul_nonneg_iff_of_pos_left h0).1 h.1, le_of_mul_le_mul_left h.2 h0⟩
  · have ex : ∀ r, (mv S τ Z β' s').O r e i j = ∑ p, ∑ q, Z.O (τ * r) e p q * ((τ : ℂ) * S (Matrix.single p q 1) i j) := fun r => by
      show ((τ : ℂ) • S (Z.O (τ * r) e)) i j = _
      conv_lhs => rw [Matrix.matrix_eq_sum_single (Z.O (τ * r) e)]
      simp only [map_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      rw [show Matrix.single p q (Z.O (τ * r) e p q) = (Z.O (τ * r) e p q) • (Matrix.single p q (1:ℂ) : Matrix n n ℂ) by rw [Matrix.smul_single, smul_eq_mul, mul_one],
        map_smul, Matrix.smul_apply, smul_eq_mul]; ring
    choose C hC using fun p q => (hZ.slope e p q).2
    refine ⟨?_, ∑ p, ∑ q, |C p q| * ‖(τ : ℂ) * S (Matrix.single p q 1) i j‖, fun r => ?_⟩
    · simp only [ex]
      exact Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun q _ => ((hZ.slope e p q).1.comp (measurable_const_mul τ)).mul_const _
    · rw [ex]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ => ?_))
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right ((hC p q _).trans (le_abs_self _)) (norm_nonneg _)

theorem term_mv {S : Matrix n n ℂ →ₐ[ℂ] Matrix k k ℂ} (hS : Tr S) {Z : Src n T X E} (hZ : Z.Ok) {τ β' : ℝ} (h0 : 0 < τ) (hβ : Z.β = τ * β') {s' : T → ℝ} (hs : ∀ t, Z.s t = τ * s' t)
    (x : Fin 4 → Coord T X E) (N : ℕ) (y : Fld) : term (mv S τ Z β' s') x N y = term Z x N y := by
  have pt : ∀ r : Fin N → ℝ, lord β' ((τ : ℂ) • S Z.Y) (An (mv S τ Z β' s') x y N r) (tn (mv S τ Z β' s') x N r) =
      (τ : ℂ) ^ N * lord Z.β Z.Y (An Z x y N (τ • r)) (tn Z x N (τ • r)) := fun r => by
    have e1 : An (mv S τ Z β' s') x y N r = fun p => (Fin.append (fun _ : Fin 4 => (1:ℂ)) (fun _ : Fin N => (τ : ℂ)) p) • S (An Z x y N (τ • r) p) := by
      funext p
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · simp only [An, Fin.append_left, one_smul, map_add, map_one, map_smul]
        congr 2
        unfold Bb; rcases x i with ⟨t,b⟩ | e
        · rfl
        · exact (map_zero S).symm
      · simp only [An, Fin.append_right, map_sum, map_smul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [smul_comm]
        congr 1
        unfold Ob; rcases x q with b | e
        · simp
        · rfl
    have e2 : (fun p => τ * tn (mv S τ Z β' s') x N r p) = tn Z x N (τ • r) := by
      funext p
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · simp only [tn, Fin.append_left]
        unfold bt; rcases x i with ⟨t,b⟩ | e
        · exact (hs t).symm
        · simp
      · simp only [tn, Fin.append_right]; rfl
    rw [e1, lord_smul, lord_mv hS hZ.herm h0, e2, ← hβ, Fin.prod_univ_add]
    simp
  have cr : ∀ (β : ℝ), (Measure.pi fun _ : Fin N => (volume : Measure ℝ).restrict (Set.Ioc 0 β)) = (volume : Measure (Fin N → ℝ)).restrict (Set.univ.pi fun _ => Set.Ioc 0 β) := fun β => by
    rw [volume_pi, Measure.restrict_pi_pi]
  unfold term cube
  congr 1
  show ∫ r, lord β' ((τ : ℂ) • S Z.Y) (An (mv S τ Z β' s') x y N r) (tn (mv S τ Z β' s') x N r) ∂(Measure.pi fun _ : Fin N => (volume : Measure ℝ).restrict (Set.Ioc 0 β')) = _
  simp only [pt]
  rw [cr, cr, integral_const_mul, Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Fin N → ℝ))) (fun r => lord Z.β Z.Y (An Z x y N r) (tn Z x N r)) _ h0]
  have se : τ • (Set.univ.pi fun _ : Fin N => Set.Ioc 0 β') = Set.univ.pi fun _ : Fin N => Set.Ioc 0 Z.β := by
    ext r
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ h0.ne']
    simp only [Set.mem_univ_pi, Pi.smul_apply, smul_eq_mul, Set.mem_Ioc]
    refine forall_congr' fun j => ?_
    rw [hβ, inv_mul_le_iff₀ h0]
    exact and_congr_left fun _ => ⟨fun h => by have := mul_pos h0 h; rwa [mul_inv_cancel_left₀ h0.ne'] at this, fun h => by positivity⟩
  rw [se, Module.finrank_fin_fun, Complex.real_smul, ← mul_assoc]
  have : (τ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  push_cast
  rw [mul_inv_cancel₀ (pow_ne_zero _ this), one_mul]

/-- **the exact jet does not change** -/
theorem zex_mv [Nonempty (Coord T X E)] {S : Matrix n n ℂ →ₐ[ℂ] Matrix k k ℂ} (hS : Tr S) {Z : Src n T X E} (hZ : Z.Ok) {τ β' : ℝ} (h0 : 0 < τ) (hβ : Z.β = τ * β') {s' : T → ℝ}
    (hs : ∀ t, Z.s t = τ * s' t) : zex Z = zex (mv S τ Z β' s') :=
  Tj.uniq fun x => ⟨1, one_pos, psi Z x, psi_jet hZ x, (psi_jet (mv_ok hS hZ h0 hβ hs) x).congr one_pos fun y _ => by
    unfold psi; exact tsum_congr fun N => term_mv hS hZ h0 hβ hs x N y⟩
#print axioms zex_mv
end FH.W15

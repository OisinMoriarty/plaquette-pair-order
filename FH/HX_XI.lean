/-
FH.HX_XI: the bootstrap (H26): along three filters whose weights differ by at most `N^{1/8}` the failures of the first two are `O(ε²)`, uniformly in `ε`; hence `Cut`, `Let`
with constants uniform in `ε` (`cutF`).
-/
import FH.HX_XH

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.Pe
open FH.HI FH.HR FH.HX
open FH.HX.Pm (Pr)

/-- arithmetic of (H26) -/
lemma step_num {C c κ M p s' X X' X0 B E : ℝ} (hC : 1 ≤ C) (hc : 1 ≤ c) (k0 : 0 < κ) (k1 : κ ≤ 1) (M1 : 1 ≤ M) (hp : κ^4 ≤ p) (s0 : 0 ≤ s') (hpp : s'^2 ≤ M * p) (B0 : 0 ≤ B)
    (hX' : X' ≤ B * s') (hX0 : X0 ≤ 13 * C) (hE : E ≤ 1/2 * (s' * (c * (1 + B) * κ * s') + 2 * (c * κ^5 * (1 + X0)))) (h : X^2 ≤ C * (13 * p + κ * E)) :
    X^2 ≤ (C * (13 + c * (1 + 13 * C)) + C * c) * (1 + κ^2 * M * (1 + B)) * p := by
  have p0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have a : κ * E ≤ c * (κ^2 * M * (1 + B)) * p + c * (1 + 13 * C) * p := by
    have e1 : s' * (c * (1 + B) * κ * s') ≤ c * (1 + B) * κ * (M * p) := by
      calc _ = c * (1 + B) * κ * s'^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hpp (by positivity)
    have e2 : c * κ^5 * (1 + X0) ≤ c * κ^5 * (1 + 13 * C) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e3 : κ * κ^5 ≤ p := by
      calc κ * κ^5 = κ^4 * κ^2 := by ring
        _ ≤ κ^4 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ k0.le k1) (by positivity)
        _ ≤ _ := by linarith
    have e4 : 0 ≤ c * (1 + B) * κ * (M * p) := by positivity
    calc κ * E ≤ κ * (c * (1 + B) * κ * (M * p) + c * κ^5 * (1 + 13 * C)) := mul_le_mul_of_nonneg_left (by linarith) k0.le
      _ = c * (κ^2 * M * (1 + B)) * p + c * (1 + 13 * C) * (κ * κ^5) := by ring
      _ ≤ _ := by have := mul_le_mul_of_nonneg_left e3 (show 0 ≤ c * (1 + 13 * C) by positivity); linarith
  have z : 0 ≤ κ^2 * M * (1 + B) := by positivity
  set Y := κ^2 * M * (1 + B)
  have := mul_le_mul_of_nonneg_left (add_le_add_left a (13 * p)) (show 0 ≤ C by linarith)
  refine h.trans (this.trans ?_)
  have r : (C * (13 + c * (1 + 13 * C)) + C * c) * (1 + Y) * p - C * (13 * p + (c * Y * p + c * (1 + 13 * C) * p)) = C * (13 + c * (1 + 13 * C)) * Y * p + C * c * p := by ring
  have : 0 ≤ C * (13 + c * (1 + 13 * C)) * Y * p + C * c * p := by positivity
  linarith
/-- two steps -/
lemma two_num {C A κ M B1 : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) (M1 : 1 ≤ M) (hκ : κ * M^8 = 1) (k0 : 0 < κ) (B0 : 0 ≤ B1) (h1 : B1^2 ≤ A * (1 + κ^2 * M * (1 + 13 * C * M^16))) :
    B1 ≤ A * (2 + 13 * C) * M ∧ A * (1 + κ^2 * M * (1 + A * (2 + 13 * C) * M)) ≤ A * (2 + A * (2 + 13 * C)) := by
  have M0 : 0 < M := by linarith
  have k16 : κ^2 * M^16 = 1 := by calc _ = (κ * M^8)^2 := by ring
                                   _ = 1 := by rw [hκ, one_pow]
  have k2 : κ^2 * M^2 ≤ 1 := by
    rw [← k16]; exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ M1 (by norm_num)) (by positivity)
  have k3 : κ^2 * M ≤ 1 := by
    rw [← k16]; exact mul_le_mul_of_nonneg_left (le_self_pow₀ M1 (by norm_num)) (by positivity)
  constructor
  · have q : A * (1 + κ^2 * M * (1 + 13 * C * M^16)) ≤ A * (2 + 13 * C) * M := by
      have : κ^2 * M * (1 + 13 * C * M^16) = κ^2 * M + 13 * C * M * (κ^2 * M^16) := by ring
      rw [this, k16, mul_one]
      have z : 1 + (κ^2 * M + 13 * C * M) ≤ (2 + 13 * C) * M := by
        have : (2 + 13 * C) * M = 2 * M + 13 * C * M := by ring
        linarith
      calc _ ≤ A * ((2 + 13 * C) * M) := mul_le_mul_of_nonneg_left z (by linarith)
        _ = _ := by ring
    have one : 1 ≤ A * (2 + 13 * C) * M := one_le_mul_of_one_le_of_one_le (by nlinarith) M1
    refine le_of_sq_le_sq ((h1.trans q).trans ?_) (by linarith)
    nlinarith
  · refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    have : κ^2 * M * (1 + A * (2 + 13 * C) * M) = κ^2 * M + A * (2 + 13 * C) * (κ^2 * M^2) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left k2 (show 0 ≤ A * (2 + 13 * C) by positivity)
    linarith

section M
variable {D : Local} (hD : D.Good)
/-- failures of `V`, on the scale of `ε`, in the form in which they enter the brackets -/
def XV (D : Local) {L : ℕ} [NeZero L] (ε : ℝ) (ρ V : FOp L) : ℝ := (Nn L)⁻¹ / ε * Real.sqrt (Nn L) * Real.sqrt (fS D ρ V)
lemma XV_nn {L : ℕ} [NeZero L] {ε : ℝ} (h : 0 < ε) (ρ V : FOp L) : 0 ≤ XV D ε ρ V := by have := Nn_pos (L := L); unfold XV; positivity
lemma XV_sq {L : ℕ} [NeZero L] {ε : ℝ} (h : 0 < ε) (ρ V : FOp L) : XV D ε ρ V ^ 2 = (Nn L)⁻¹ / ε^2 * fS D ρ V := by
  have := Nn_pos (L := L); unfold XV; rw [mul_pow, mul_pow, Real.sq_sqrt this.le, Real.sq_sqrt (fS_nn _)]; field_simp
include hD
/-- the cut-off structure in a state -/
lemma cutOf {φ φ' : ℝ → ℝ} {w c : ℝ} (h : Pr φ φ' w) (hc : 1 ≤ c) {L : ℕ} [NeZero L] {ε μ : ℝ} (e0 : 0 < ε) {ρ : FOp L} (st : IsState ρ)
    (b : ∀ V : FOp L, sn ρ (brk (Hmu D L ε μ) (fnP (bp D.bF 0) φ) * V) ≤ c * Zs D ε ρ V ∧ sn ρ (brk (fnP (bp D.bF 0) φ) (brk (Hmu D L ε μ) (fnP (bp D.bF 0) φ)) * V) ≤ c * (Nn L)⁻¹ * Zs D ε ρ V ∧
      sn ρ ((1 - fnP (bp D.bF 0) φ') * Hmu D L ε μ * fnP (bp D.bF 0) φ * V) ≤ c * (Nn L)⁻¹^5 * Zs D ε ρ V)
    {B z : ℝ} (hB : 0 ≤ B) (hx : XV D ε ρ (fnP (bp D.bF 0) φ') ≤ B * sn ρ (fnP (bp D.bF 0) φ')) (hz : Zs D ε ρ (fnP (bp D.bF 0) φ) ≤ z) :
    Cut (c * (1 + B)) (Nn L)⁻¹ (c * (Nn L)⁻¹^5 * z) ρ (Hmu D L ε μ) (fnP (bp D.bF 0) φ) (fnP (bp D.bF 0) φ') := by
  have k0 : 0 ≤ (Nn L)⁻¹ := kN
  have B1 := (inst hD (L := L)).le _ (inst hD (L := L)).b
  have Zg : Zs D ε ρ (fnP (bp D.bF 0) φ') ≤ (1 + B) * sn ρ (fnP (bp D.bF 0) φ') := by
    show sn ρ _ + XV D ε ρ _ ≤ _; linarith
  have Z0 : 0 ≤ Zs D ε ρ (fnP (bp D.bF 0) φ : FOp L) := add_nonneg (sn_nn _) (XV_nn e0 _ _)
  refine ⟨by nlinarith, k0, mul_nonneg (by positivity) (Z0.trans hz), fnP_h _ _, fnP_h _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [fnP_mul]; congr 1; funext t; by_cases y : φ t = 0
    · rw [y, zero_mul]
    · rw [h.one t y, mul_one]
  · rw [fnP_mul]; congr 1; funext t; by_cases y : φ t = 0
    · rw [y, mul_zero]
    · rw [h.one t y, one_mul]
  · exact fnP_le B1 zero_le_one fun t _ _ => by rw [abs_of_nonneg (h.b t).1]; exact (h.b t).2
  · exact fnP_le B1 zero_le_one fun t _ _ => by rw [abs_of_nonneg (h.b' t).1]; exact (h.b' t).2
  · refine (b _).1.trans ((mul_le_mul_of_nonneg_left Zg (by linarith)).trans (le_of_eq (by ring)))
  · refine (b _).2.1.trans ((mul_le_mul_of_nonneg_left Zg (by positivity)).trans (le_of_eq (by ring)))
  · exact (b _).2.2.trans (mul_le_mul_of_nonneg_left hz (by positivity))
/-- failures do not increase under filters -/
lemma XV_le {L : ℕ} [NeZero L] {ε : ℝ} (e0 : 0 < ε) {ρ : FOp L} (st : IsState ρ) {A : FOp L} (hA : Cm D A) {a : ℝ} (ha : opN A ≤ a) (V : FOp L) : XV D ε ρ (A * V) ≤ a * XV D ε ρ V := by
  have hN := Nn_pos (L := L)
  have a0 := (opN_nonneg A).trans ha
  have f := fS_mul (D := D) st (hA.q hD) V
  have : Real.sqrt (fS D ρ (A * V)) ≤ a * Real.sqrt (fS D ρ V) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (fS_nn _)]
    exact f.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (opN_nonneg _) ha 2) (fS_nn _))
  unfold XV; have := mul_le_mul_of_nonneg_left this (show 0 ≤ (Nn L)⁻¹ / ε * Real.sqrt (Nn L) by positivity); linarith
omit hD in
lemma Cut.mono {n : Type} [Fintype n] [DecidableEq n] {c c' κ e e' : ℝ} {ρ H g g' : Matrix n n ℂ} (h : Cut c κ e ρ H g g') (hc : c ≤ c') (he : e ≤ e') : Cut c' κ e' ρ H g g' :=
  ⟨h.c1.trans hc, h.k0, h.e0.trans he, h.gh, h.gh', h.gg, h.gg', h.g1, h.g1', h.C.trans (mul_le_mul_of_nonneg_right hc (sn_nn _)),
    h.gC.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc h.k0) (sn_nn _)), h.s1.trans he⟩
/-- `Cut` and `Let` for a pair of filters whose failures are `O(ε²)` -/
theorem cutLet {φ φ' : ℝ → ℝ} {w c : ℝ} (h : Pr φ φ' w) (hc : 1 ≤ c) {L : ℕ} [NeZero L] {ε μ : ℝ} (e0 : 0 < ε) {ρ : FOp L} (st : IsState ρ)
    (b : ∀ V : FOp L, let H := Hmu D L ε μ; let g : FOp L := fnP (bp D.bF 0) φ; let g' : FOp L := fnP (bp D.bF 0) φ'; let κ := (Nn L)⁻¹
      sn ρ (brk H g * V) ≤ c * Zs D ε ρ V ∧ sn ρ (brk g (brk H g) * V) ≤ c * κ * Zs D ε ρ V ∧ sn ρ ((1 - g') * H * g * V) ≤ c * κ^5 * Zs D ε ρ V ∧
      ∀ A ∈ NS D L, Aᴴ ∈ NS D L → Cm D A → Cm D Aᴴ → opN (brk g A) ≤ c * κ ∧ opN (brk Aᴴ (brk g A)) ≤ c * κ^2 ∧ opN (g * A * (1 - g')) ≤ c * κ^5 ∧
        sn ρ (brk A (brk H g) * V) ≤ c * κ * Zs D ε ρ V ∧ sn ρ (brk Aᴴ (brk H A) * V) ≤ c * κ * Zs D ε ρ V)
    {B X0 : ℝ} (hB : 0 ≤ B) (h0 : 0 ≤ X0) (hx1 : XV D ε ρ 1 ≤ X0) (hx : XV D ε ρ (fnP (bp D.bF 0) φ') ≤ B * sn ρ (fnP (bp D.bF 0) φ')) (hx' : XV D ε ρ (fnP (bp D.bF 0) φ) ≤ B * sn ρ (fnP (bp D.bF 0) φ)) :
    Cut (c * (1 + B + X0)) (Nn L)⁻¹ (c * (1 + B + X0) * (Nn L)⁻¹^5) ρ (Hmu D L ε μ) (fnP (bp D.bF 0) φ) (fnP (bp D.bF 0) φ') ∧
    ∀ q, Let (c * (1 + B + X0)) (Nn L)⁻¹ (c * (1 + B + X0) * (Nn L)⁻¹^5) ρ (Hmu D L ε μ) (fnP (bp D.bF 0) φ) (fnP (bp D.bF 0) φ') (bp D.bF q) ∧
      Let (c * (1 + B + X0)) (Nn L)⁻¹ (c * (1 + B + X0) * (Nn L)⁻¹^5) ρ (Hmu D L ε μ) (fnP (bp D.bF 0) φ) (fnP (bp D.bF 0) φ') (bp D.bF q)ᴴ := by
  have k0 : 0 ≤ (Nn L)⁻¹ := kN
  have I := inst hD (L := L)
  have B1 := I.le _ I.b
  have cg := cm_g hD (L := L) φ
  have g1 : opN (fnP (bp D.bF 0) φ : FOp L) ≤ 1 := fnP_le B1 zero_le_one fun t _ _ => by rw [abs_of_nonneg (h.b t).1]; exact (h.b t).2
  have Zg0 : Zs D ε ρ (fnP (bp D.bF 0) φ : FOp L) ≤ 1 + X0 := by
    have a := (sn_le st (fnP (bp D.bF 0) φ : FOp L)).trans g1
    have b := XV_le hD e0 st cg g1 (1 : FOp L); rw [mul_one, one_mul] at b
    show sn ρ _ + XV D ε ρ _ ≤ _; linarith
  have K := cutOf hD h hc e0 st (fun V => ⟨(b V).1, (b V).2.1, (b V).2.2.1⟩) hB hx Zg0
  have cc : c * (1 + B) ≤ c * (1 + B + X0) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have c1' : c ≤ c * (1 + B + X0) := le_mul_of_one_le_right (by linarith) (by linarith)
  have K' : Cut (c * (1 + B + X0)) (Nn L)⁻¹ (c * (1 + B + X0) * (Nn L)⁻¹^5) ρ (Hmu D L ε μ) (fnP (bp D.bF 0) φ) (fnP (bp D.bF 0) φ') :=
    K.mono cc (by calc _ = c * (1 + X0) * (Nn L)⁻¹^5 := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by positivity))
  refine ⟨K', ?_⟩
  set g : FOp L := fnP (bp D.bF 0) φ
  set g' : FOp L := fnP (bp D.bF 0) φ'
  have sg : sn ρ g ≤ sn ρ g' := by
    calc sn ρ g = sn ρ (g * g') := by rw [K.gg]
      _ ≤ _ := (sn_mul st _ _).trans (mul_le_of_le_one_left (sn_nn _) g1)
  have Zg : Zs D ε ρ g ≤ (1 + B) * sn ρ g := by show sn ρ _ + XV D ε ρ _ ≤ _; linarith
  have Zg' : Zs D ε ρ g' ≤ (1 + B) * sn ρ g' := by show sn ρ _ + XV D ε ρ _ ≤ _; linarith
  have lt : ∀ A : FOp L, A ∈ NS D L → Aᴴ ∈ NS D L → Cm D A → Cm D Aᴴ → Let (c * (1 + B + X0)) (Nn L)⁻¹ (c * (1 + B + X0) * (Nn L)⁻¹^5) ρ (Hmu D L ε μ) g g' A := fun A hA hA' cA cA' => by
    have bA := fun V => (b V).2.2.2 A hA hA' cA cA'
    have up : ∀ {V : FOp L} {s : ℝ}, 0 ≤ s → Zs D ε ρ V ≤ (1 + B) * s → c * (Nn L)⁻¹ * Zs D ε ρ V ≤ c * (1 + B + X0) * (Nn L)⁻¹ * s := fun {V s} hs hV => by
      calc _ ≤ c * (Nn L)⁻¹ * ((1 + B) * s) := mul_le_mul_of_nonneg_left hV (by positivity)
        _ = c * (1 + B) * ((Nn L)⁻¹ * s) := by ring
        _ ≤ c * (1 + B + X0) * ((Nn L)⁻¹ * s) := mul_le_mul_of_nonneg_right cc (by positivity)
        _ = _ := by ring
    refine ⟨I.le _ hA, (bA 1).1.trans (mul_le_mul_of_nonneg_right c1' k0), (bA 1).2.1.trans (mul_le_mul_of_nonneg_right c1' (by positivity)), (bA g').2.2.2.1.trans (up (sn_nn _) Zg'),
      (bA g).2.2.2.1.trans (up (sn_nn _) (Zg.trans (mul_le_mul_of_nonneg_left sg (by linarith)))), (bA g).2.2.2.2.trans (up (sn_nn _) Zg), (bA 1).2.2.1.trans (mul_le_mul_of_nonneg_right c1' (by positivity)), ?_⟩
    set Dl := Aᴴ * A + A * Aᴴ
    have a1 := I.le _ hA; have a2 := I.le _ hA'
    have D2 : opN Dl ≤ 2 := (opN_add _ _).trans (by linarith [FH.HX.Pm.mul3 a2 a1, FH.HX.Pm.mul3 a1 a2])
    have cD : Cm D Dl := (cA'.mul cA).add (cA.mul cA')
    have z : Zs D ε ρ (Dl * g) ≤ 2 * (1 + X0) := by
      have a := (sn_mul st Dl g).trans (mul_le_mul D2 ((sn_le st g).trans g1) (sn_nn _) (by norm_num))
      have b1 := XV_le hD e0 st cD D2 g
      have b2 := XV_le hD e0 st cg g1 (1 : FOp L); rw [mul_one, one_mul] at b2
      show sn ρ _ + XV D ε ρ _ ≤ _; linarith
    refine (b (Dl * g)).2.2.1.trans ?_
    calc _ ≤ c * (Nn L)⁻¹^5 * (2 * (1 + X0)) := mul_le_mul_of_nonneg_left z (by positivity)
      _ = 2 * (c * (1 + X0) * (Nn L)⁻¹^5) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) (by positivity)) (by norm_num)
  exact fun q => ⟨lt _ (bq_NS hD q).1 (bq_NS hD q).2 (cm_b hD q).1 (cm_b hD q).2, lt _ (bq_NS hD q).2 (by rw [conjTranspose_conjTranspose]; exact (bq_NS hD q).1) (cm_b hD q).2 (by rw [conjTranspose_conjTranspose]; exact (cm_b hD q).1)⟩
end M
end FH.HX.Pe
#print axioms FH.HX.Pe.cutOf
#print axioms FH.HX.Pe.two_num
#print axioms FH.HX.Pe.XV_le
#print axioms FH.HX.Pe.cutLet

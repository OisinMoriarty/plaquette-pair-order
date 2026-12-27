/-
FH.B86T_ClockSum. One stage of the clock recursion, first half: the corrections (H15), their sum at one cell, and the
residual 1 - exp(-V[Q]).
-/
import FH.B86T_ClockOne
import FH.B86A_Allow
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86T
open Classical FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B FH.B86D
open FH.C86Z (InnerJ PotJ LabelJ FamJ insideJ markedJ denJ innerNumJ numJ trialJ triesJ correctionJ earlier excludeJ sumJ intJ newPotJ resJ)
open FH.W13 (Jet Legal)
open FH.W13.Slot (vacant)
open FH.B86A (re next)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] {S : Finset α}
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ CK : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M 0} {δ : ℝ≥0∞} {B : F.ι → ℝ} {Λ : ℝ}
  {W : InnerJ α M} {P : PotJ α U} {f : FamJ α F}

/-- the clock state of a stage: second allowance B, growth Λ -/
structure Clk (S : Finset α) (δ : ℝ≥0∞) (c : Cst) (R₀ : ℝ) (j : ℕ) {U : Pot M} {F : Fam M 0} (P : PotJ α U) (f : FamJ α F)
    (B : F.ι → ℝ) (Λ : ℝ) : Prop where
  one : 1 ≤ Λ
  le : ∀ a, (F.lab a).A ≤ B a
  ble : BLe c (re F B) (c.lam R₀ j) 1
  lab : ∀ a, LabClock S c.κ (er ((F.lab a).m * B a * Λ) * δ) (f.lab a)
  site : SiteLeg P S (er Λ * δ)

/-- the constant of a correction -/
def corC (c : Cst) (CK : ℝ) : ℝ := 4*stepC c CK + c.c₀ + 10
/-- the constant of a residual -/
def resC (c : Cst) (CK : ℝ) : ℝ := corC c CK + 11664*c.Cv^2

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok) (hCK : 0 ≤ CK)
  (hl : ∀ a, Legal ok (f.lab a)) (h0 : f.Proj 0) (w0 : W.Proj 0) (p0 : P.Proj 0)
  (kc : KerClock ok W S δ CK (c.Rj R₀ j)) (k : Clk S δ c R₀ j P f B Λ)
local notation "R" => c.Rj R₀ j

theorem poly_exp {x : ℝ} (hx : 1 ≤ x) : 2*x^6*(2*x+4) ≤ Real.exp (10*x^3) := by
  have h := Real.pow_div_factorial_le_exp (10*x^3) (by positivity) 3
  refine le_trans ?_ h
  have h1 : x ≤ x^3 := le_self_pow₀ hx (by norm_num)
  have h2 : 1 ≤ x^3 := one_le_pow₀ hx
  have h3 : (0:ℝ) ≤ x^6 := by positivity
  have h4 : (10*x^3)^3/((Nat.factorial 3 : ℕ):ℝ) = 500/3*(x^6*x^3) := by
    norm_num [Nat.factorial]; ring
  rw [h4]
  have h5 : 2*x+4 ≤ 6*x^3 := by linarith
  have h6 := mul_le_mul_of_nonneg_left h5 h3
  have h7 : 0 ≤ x^6*x^3 := by positivity
  nlinarith

include hM hc th st k in
theorem B0 (a) : 0 ≤ B a := (st.lab a).1.A0.trans (k.le a)

include hM hc th st in
theorem flag_le {a : F.ι} (ha : Elig (2^j) (F.lab a)) : c.c₀ * (F.lab a).fsum ≤ c.c₀ * R^3 := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  refine mul_le_mul_of_nonneg_left ?_ hc.c0.1.le
  have h := (st.lab a).2.2.2.2.1
  have h2 : ((F.lab a).m : ℝ) / 2 ^ j ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]; have : (F.lab a).m < 2 * 2 ^ j := ha
    exact_mod_cast this.le
  have h3 : R ^ (3/2:ℝ) ≤ R^3 := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le r1 (by norm_num)
  have h4 : 0 ≤ R ^ (3/2:ℝ) := Real.rpow_nonneg (by linarith) _
  calc _ ≤ 1 / 8 * R ^ (3 / 2 : ℝ) * ((F.lab a).m / 2 ^ j) := h
    _ ≤ 1/8 * R ^ (3/2:ℝ) * 2 := by gcongr
    _ ≤ _ := by linarith

include hM hc th st in
theorem mass_le {a : F.ι} (ha : Elig (2^j) (F.lab a)) : ((F.lab a).m : ℝ) ≤ 2*R := by
  have : (F.lab a).m < 2 * 2 ^ j := ha
  have h1 : ((F.lab a).m : ℝ) ≤ 2 * 2^j := by exact_mod_cast this.le
  have h2 := FH.R6.Rj_ge hc th.h1 j
  have h3 : (2:ℝ)^j ≤ 4^j := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h4 := th.h1
  have h5 : (4:ℝ)^j ≤ R₀ * 4^j := le_mul_of_one_le_left (by positivity) h4
  linarith

include hM hc th st hCK k in
/-- arithmetic of (H15) -/
theorem cor_num {a : F.ι} (ha : Elig (2^j) (F.lab a)) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ (2*R+4) * B a * Λ) :
    (M.nT 0 R : ℝ≥0∞) * (crudeZ c CK R ^4 * er y) ≤ er (((re F B).lab a).book c.c₀ * Λ * Real.exp (corC c CK * R^3)) := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  have b0 := B0 hM hc th st k a
  have l0 := k.one
  have hn : (M.nT 0 R : ℝ≥0∞) ≤ er (2*R^6) := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal (hM.geo.nT 0 R (FH.R6.Rj_ge0 hc th.h1 j))
  have e4 : crudeZ c CK R ^ 4 = er (Real.exp (4*stepC c CK * R^3)) := by
    unfold crudeZ
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [e4, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine (mul_le_mul_right' hn _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hf := flag_le hM hc th st ha
  have e5 : ((re F B).lab a).book c.c₀ = B a * Real.exp (-(c.c₀ * (F.lab a).fsum)) := rfl
  rw [e5]
  have h1 := poly_exp r1
  have h2 : 1 ≤ Real.exp (c.c₀*R^3 - c.c₀ * (F.lab a).fsum) := Real.one_le_exp (by linarith)
  have e6 : Real.exp (-(c.c₀ * (F.lab a).fsum)) * Real.exp (corC c CK * R^3) =
      Real.exp (4*stepC c CK * R^3) * Real.exp (10*R^3) * Real.exp (c.c₀*R^3 - c.c₀ * (F.lab a).fsum) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold corC; ring
  calc 2*R^6 * (Real.exp (4*stepC c CK * R^3) * y) ≤ 2*R^6 * (Real.exp (4*stepC c CK * R^3) * ((2*R+4) * B a * Λ)) := by gcongr
    _ = (B a * Λ) * (Real.exp (4*stepC c CK * R^3) * (2*R^6*(2*R+4)) * 1) := by ring
    _ ≤ (B a * Λ) * (Real.exp (4*stepC c CK * R^3) * Real.exp (10*R^3) * Real.exp (c.c₀*R^3 - c.c₀ * (F.lab a).fsum)) := by
        gcongr
    _ = _ := by rw [← e6]; ring

include hM hc th st hok hCK hl h0 w0 p0 kc k in
/-- the sum over the trials -/
theorem tries_leg {a : F.ι} (ha : Elig (2^j) (F.lab a)) {q : Tr M (M.nT 0 R)} (hq : TCl (F.lab a).anchor R q) (ω : M.Hist) (G : ML M)
    (hG : ¬ M.has (M.B (F.lab a).anchor (4*R)) G) :
    ∑ i, leg S (trialJ W P (f.lab a) q i ω G) ≤ er (((re F B).lab a).book c.c₀ * Λ * Real.exp (corC c CK * R^3)) * δ ∧
    ∑ i, B86D.ze (trialJ W P (f.lab a) q i ω G) ≤ er (((re F B).lab a).book c.c₀ * Real.exp (corC c CK * R^3)) := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  have b0 := B0 hM hc th st k a
  have l0 := k.one
  have A0 := (st.lab a).1.A0
  have hE := FH.R6.CN.El.of hM hc th st a ha
  have H := fun i => trial_leg hM hc th st hok hCK hE (hl a) (h0 a) w0 p0 kc k.site (k.lab a) hq i ω G hG
  constructor
  · refine (Finset.sum_le_sum fun i _ => (H i).1).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e : er ((F.lab a).m * B a * Λ) * δ + 2*(er (F.lab a).A * (er Λ * δ + δ)) ≤ er ((2*R+4) * B a * Λ) * δ := by
      have h1 : er Λ * δ + δ ≤ er (2*Λ) * δ := by
        calc _ ≤ er Λ * δ + er Λ * δ := by
              gcongr; exact le_mul_of_one_le_left' (by rw [ENNReal.one_le_ofReal]; exact l0)
          _ = _ := by rw [← add_mul, ← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 2; ring
      calc _ ≤ er ((F.lab a).m * B a * Λ) * δ + 2*(er (B a) * (er (2*Λ) * δ)) := by
            gcongr; exact k.le a
        _ = er ((F.lab a).m * B a * Λ + 2*(B a * (2*Λ))) * δ := by
            have e0 : er (2*(B a * (2*Λ))) = 2*(er (B a) * er (2*Λ)) := by
              rw [← ENNReal.ofReal_mul b0, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
            rw [ENNReal.ofReal_add (by positivity) (by positivity), e0]; ring
        _ ≤ _ := by
            refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
            have := mass_le hM hc th st ha
            have h2 : 0 ≤ B a * Λ := by positivity
            nlinarith
    refine (mul_le_mul_left' (mul_le_mul_left' e _) _).trans ?_
    rw [← mul_assoc (crudeZ c CK R ^4), ← mul_assoc]
    exact mul_le_mul_right' (cor_num hM hc th st hCK k ha (by positivity) le_rfl) _
  · refine (Finset.sum_le_sum fun i _ => (H i).2).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have z1 := one_crude (j := j) hM hc th hCK
    have k1 : Clk S δ c R₀ j P f B Λ := k
    have h2 : (M.nT 0 R : ℝ≥0∞) * (crudeZ c CK R ^2 * er (F.lab a).A) ≤ (M.nT 0 R : ℝ≥0∞) * (crudeZ c CK R ^4 * er ((2*R+4)*B a)) := by
      gcongr
      · exact z1
      · norm_num
      · exact (k.le a).trans (le_mul_of_one_le_left b0 (by linarith))
    refine h2.trans ?_
    -- the same arithmetic with growth 1
    have r0 : (0:ℝ) ≤ (2*R+4)*B a := by positivity
    have hn : (M.nT 0 R : ℝ≥0∞) ≤ er (2*R^6) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hM.geo.nT 0 R (FH.R6.Rj_ge0 hc th.h1 j))
    have e4 : crudeZ c CK R ^ 4 = er (Real.exp (4*stepC c CK * R^3)) := by
      unfold crudeZ
      rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
    rw [e4, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine (mul_le_mul_right' hn _).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hf := flag_le hM hc th st ha
    have e5 : ((re F B).lab a).book c.c₀ = B a * Real.exp (-(c.c₀ * (F.lab a).fsum)) := rfl
    rw [e5]
    have h1 := poly_exp r1
    have h3 : 1 ≤ Real.exp (c.c₀*R^3 - c.c₀ * (F.lab a).fsum) := Real.one_le_exp (by linarith)
    have e6 : Real.exp (-(c.c₀ * (F.lab a).fsum)) * Real.exp (corC c CK * R^3) =
        Real.exp (4*stepC c CK * R^3) * Real.exp (10*R^3) * Real.exp (c.c₀*R^3 - c.c₀ * (F.lab a).fsum) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; unfold corC; ring
    calc _ = B a * (Real.exp (4*stepC c CK * R^3) * (2*R^6*(2*R+4)) * 1) := by ring
      _ ≤ B a * (Real.exp (4*stepC c CK * R^3) * Real.exp (10*R^3) * Real.exp (c.c₀*R^3 - c.c₀ * (F.lab a).fsum)) := by gcongr
      _ = _ := by rw [← e6]; ring

include hM hc th st hok hCK hl h0 w0 p0 kc k in
/-- **(H15)**: the clock of a correction, for every history -/
theorem cor_leg {a : F.ι} (ha : Elig (2^j) (F.lab a)) (ω : M.Hist) (G : ML M) :
    leg S (correctionJ W P (f.lab a) R ω G) ≤ er (((re F B).lab a).book c.c₀ * Λ * Real.exp (corC c CK * R^3)) * δ := by
  unfold correctionJ
  by_cases hG : M.has (M.B (F.lab a).anchor (4*R)) G
  · unfold excludeJ; rw [if_pos hG, leg_zero]; exact zero_le _
  · obtain ⟨p,t⟩ := FH.R6.CN.tr_ok hM hc th st (F.lab a).anchor (M.nT 0 R)
    refine (leg_exclude _ _ _).trans ((leg_intJ _ _ (g := fun _ => er (((re F B).lab a).book c.c₀ * Λ * Real.exp (corC c CK * R^3)) * δ) ?_).trans
      (by rw [lintegral_const, measure_univ, mul_one]))
    exact t.mono fun q hq => (leg_finset _ _).trans (tries_leg hM hc th st hok hCK hl h0 w0 p0 kc k ha hq ω G hG).1

/-- the second book at one cell of the enlarged supports -/
def nearB (c : Cst) (R₀ : ℝ) (j : ℕ) : ℝ := 729 * c.Cv * c.Rj R₀ j ^ 3 * Real.exp (-(c.lam R₀ j * 2^j))

include hM hc th st hok k in
theorem near_book (z : M.Cell) (T : Finset {a // Elig (2^j) (F.lab a)}) (hT : ∀ a ∈ T, z ∈ M.B (F.lab a.1).anchor (4*R)) :
    ∑ a ∈ T, ((re F B).lab a.1).book c.c₀ ≤ nearB c R₀ j := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  have b0 := B0 hM hc th st k
  have h1 := FH.R6.CN.near_sum hM.gx (F := re F B) b0 k.ble z (ρ := 9*R) (by linarith) (T.map ⟨Subtype.val, Subtype.val_injective⟩) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    obtain ⟨z', h1, h2⟩ := FH.R6.CN.el_near hM hc th hok st b.2 (ρ := 4*R) (by linarith) (hT b hb)
    exact ⟨z', h1, h2.trans (by linarith)⟩)
  rw [Finset.sum_map] at h1
  have l0 := FH.R6.CN.lam0 hc th.h1 j
  calc _ ≤ ∑ a ∈ T, Real.exp (-(c.lam R₀ j * 2^j)) * (((re F B).lab a.1).book c.c₀ * Real.exp (c.lam R₀ j * (F.lab a.1).m)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_left_comm, ← Real.exp_add]
        refine le_mul_of_one_le_right (FH.R6.CN.book0 (L := (re F B).lab a.1) (b0 a.1) _) (Real.one_le_exp ?_)
        have : (2:ℝ)^j ≤ (F.lab a.1).m := by exact_mod_cast (st.lab a.1).2.1
        nlinarith
    _ = Real.exp (-(c.lam R₀ j * 2^j)) * ∑ a ∈ T, (((re F B).lab a.1).book c.c₀ * Real.exp (c.lam R₀ j * (F.lab a.1).m)) := by rw [Finset.mul_sum]
    _ ≤ Real.exp (-(c.lam R₀ j * 2^j)) * (c.Cv * (9*R)^3) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = _ := by unfold nearB; ring

include hM hc th st hok hCK hl h0 w0 p0 kc k in
/-- the new potential at one cell -/
theorem new_siteLeg : SiteLeg (newPotJ W P f R (2^j) j) S (er (nearB c R₀ j * Λ * Real.exp (corC c CK * R^3)) * δ) := by
  intro ω G z
  have l0 := k.one
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  rw [← Finset.sum_filter]
  have b0 := B0 hM hc th st k
  calc _ ≤ ∑ a ∈ T.filter (fun a => z ∈ (Vpot U F R (2^j) j).sup a), er (((re F B).lab a.1).book c.c₀ * Λ * Real.exp (corC c CK * R^3)) * δ :=
        Finset.sum_le_sum fun a _ => cor_leg hM hc th st hok hCK hl h0 w0 p0 kc k a.2 ω G
    _ = er ((∑ a ∈ T.filter (fun a => z ∈ (Vpot U F R (2^j) j).sup a), ((re F B).lab a.1).book c.c₀) * Λ * Real.exp (corC c CK * R^3)) * δ := by
        rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg, Finset.sum_mul, Finset.sum_mul]
        intro a _
        have := FH.R6.CN.book0 (L := (re F B).lab a.1) (b0 a.1) c.c₀
        positivity
    _ ≤ _ := by
        refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by linarith)) (Real.exp_pos _).le
        exact near_book hM hc th st hok k z _ fun a ha => (Finset.mem_filter.1 ha).2

variable (h4 : 69984 * c.Cv^2 ≤ c.C4)

include hM hc th st hok hCK hl h0 w0 p0 kc k h4 in
/-- the residual: constant term and clock -/
theorem res_leg {b : M.Pt} {Q : M.Cb} (hQ : TC M b R Q) (ω : M.Hist) (G : ML M) :
    leg S (resJ W P f R (2^j) j Q ω G) ≤ er (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3)) * δ ∧
    B86D.ze (resJ W P f R (2^j) j Q ω G) ≤ er (c.eps R₀ j) := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  have cv := hc.v
  have l0 := k.one
  have C4 := hc.pos.2.2.2.2
  have d0 := (FH.R6.del0 hc th.h1 (j+1)).le
  have v0 : (newPotJ W P f R (2^j) j).Proj 0 := FH.C86Z.proj_newPot w0 p0 h0 R (2^j) j
  constructor
  · unfold resJ
    rw [leg_res]
    have on : ((newPotJ W P f R (2^j) j).on (M.cells Q) ω G) vacant = (Vpot U F R (2^j) j).on (M.cells Q) 0 ω G := v0.on _ _ _
    have h1 := (FH.R6.CN.Von hM hc th hok st h4 hQ (y := 0) (by rw [norm_zero]; exact d0) ω G)
    have h2 : ‖Complex.exp (-(((newPotJ W P f R (2^j) j).on (M.cells Q) ω G) vacant))‖ₑ ≤ 2 * er (Real.exp 1) := by
      rw [on, ← ofReal_norm_eq_enorm]
      refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_mul_of_one_le_left' one_le_two)
      refine (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
      rw [norm_neg]; exact h1.1.trans (h1.2)
    have h3 := (new_siteLeg hM hc th st hok hCK hl h0 w0 p0 kc k).on (M.cells Q) ω G
    refine (mul_le_mul' h2 h3).trans ?_
    have h5 : ((M.cells Q).card : ℝ≥0∞) ≤ er (8*c.Cv*R^3) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (FH.R6.CN.card_le hM hc hQ th.h1)
    refine (mul_le_mul_left' (mul_le_mul_right' h5 _) _).trans ?_
    have n0 : 0 ≤ nearB c R₀ j := by unfold nearB; positivity
    rw [← mul_assoc, ← mul_assoc, show (2:ℝ≥0∞) = er 2 by simp, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
    have e1 : Real.exp (resC c CK * R^3) = Real.exp (11664*c.Cv^2*R^3) * Real.exp (corC c CK * R^3) := by
      rw [← Real.exp_add]; congr 1; unfold resC; ring
    rw [e1]
    have x3 : Real.exp 1 ≤ 4 := by
      have y1 := Real.add_one_le_exp (-(1/2:ℝ))
      have y2 : Real.exp (-(1/2:ℝ)) * Real.exp (-(1/2:ℝ)) * Real.exp 1 = 1 := by
        rw [← Real.exp_add, ← Real.exp_add]; norm_num
      have y3 : (1/2:ℝ) * (1/2) ≤ Real.exp (-(1/2:ℝ)) * Real.exp (-(1/2:ℝ)) := by
        apply mul_le_mul <;> linarith [Real.exp_pos (-(1/2:ℝ))]
      nlinarith [Real.exp_pos (1:ℝ)]
    have r3 : 1 ≤ R^3 := one_le_pow₀ r1
    have big : 46656*c.Cv^2 ≤ Real.exp (11664*c.Cv^2*R^3) := by
      have y1 : (11664:ℝ) ≤ 11664*c.Cv^2*R^3 := by nlinarith [mul_le_mul (one_le_pow₀ cv : 1 ≤ c.Cv^2) r3 zero_le_one (by positivity)]
      have y2 := Real.quadratic_le_exp_of_nonneg (x := 11664*c.Cv^2*R^3) (by positivity)
      have y3 : 11664*c.Cv^2 ≤ 11664*c.Cv^2*R^3 := le_mul_of_one_le_right (by positivity) r3
      nlinarith
    have E := (Real.exp_pos (-(c.lam R₀ j * 2^j))).le
    unfold nearB Cst.eps
    calc 2 * Real.exp 1 * (8*c.Cv*R^3) * (729 * c.Cv * R^3 * Real.exp (-(c.lam R₀ j * 2^j)) * Λ * Real.exp (corC c CK * R^3))
        ≤ 2 * 4 * (8*c.Cv*R^3) * (729 * c.Cv * R^3 * Real.exp (-(c.lam R₀ j * 2^j)) * Λ * Real.exp (corC c CK * R^3)) := by gcongr
      _ = (46656*c.Cv^2) * R^6 * (Real.exp (-(c.lam R₀ j * 2^j)) * Λ * Real.exp (corC c CK * R^3)) := by ring
      _ ≤ Real.exp (11664*c.Cv^2*R^3) * R^12 * (Real.exp (-(c.lam R₀ j * 2^j)) * Λ * Real.exp (corC c CK * R^3)) := by
          gcongr
          · exact r1
          · norm_num
      _ ≤ Real.exp (11664*c.Cv^2*R^3) * (c.C4*R^12) * (Real.exp (-(c.lam R₀ j * 2^j)) * Λ * Real.exp (corC c CK * R^3)) := by
          gcongr
          exact le_mul_of_one_le_left (by positivity) C4
      _ = _ := by ring
  · have e : B86D.ze (resJ W P f R (2^j) j Q ω G) = ‖resF U F R (2^j) j Q 0 ω G‖ₑ := by
      unfold B86D.ze; congr 1; exact FH.C86Z.proj_res w0 p0 h0 R (2^j) j Q ω G
    rw [e, ← ofReal_norm_eq_enorm]
    exact ENNReal.ofReal_le_ofReal (FH.R6.CN.res_le hM hc th hok st h4 hQ (by rw [norm_zero]; exact d0) ω G)

#print axioms cor_leg
#print axioms new_siteLeg
#print axioms res_leg
end FH.B86T

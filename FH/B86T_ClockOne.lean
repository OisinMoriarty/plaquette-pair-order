/-
FH.B86T_ClockOne. (H15) for one trial: the first derivatives in the coordinates S of the ratio N_i/D_i. All flags are
dropped; numerator and denominator are bounded by the crude integral of C.2 and the lower bound (C13).
-/
import FH.B86D_Leg
import FH.B86T_Actual
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86T
open Classical FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B FH.B86D
open FH.C86Z (InnerJ PotJ LabelJ FamJ insideJ markedJ denJ innerNumJ numJ trialJ triesJ correctionJ earlier excludeJ sumJ intJ)
open FH.W13 (Jet Legal)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] {S : Finset α}
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ CK : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M 0} {L : Label M 0} {δ b : ℝ≥0∞}
  {W : InnerJ α M} {P : PotJ α U} {K : LabelJ α L}

/-- **the clock of the kernel** at scale r: the derivative of the probed inner weight, integrated over the crude kernel
of any admitted plain realized cube, with no marks or with legal marks deep inside. -/
def KerClock (ok : Finset M.Cell → ML M → Prop) (W : InnerJ α M) (S : Finset α) (δ : ℝ≥0∞) (CK r : ℝ) : Prop :=
  ∀ (a : M.Pt) (Q : M.Cb), TC M a r Q → ∀ e, M.adm 0 Q e → M.plain Q e → Realized M Q e →
    ∀ G : ML M, (G = ∅ ∨ ok (M.cells Q) G) → (∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) →
      ∫⁻ ω, leg S (W.wi Q ω) ∂M.ker 0 Q G e ≤ er (Real.exp (CK * r^3)) * δ

/-- the sum of the derivatives over the functions which cover one cell -/
def SiteLeg (P : PotJ α U) (S : Finset α) (b : ℝ≥0∞) : Prop :=
  ∀ ω G z, ∑' a, (if z ∈ U.sup a then leg S (P.val a ω G) else 0) ≤ b

theorem SiteLeg.on (h : SiteLeg P S b) (X : Finset M.Cell) (ω : M.Hist) (G : ML M) :
    leg S (P.on X ω G) ≤ X.card * b := by
  refine (leg_sumJ _).trans ?_
  calc ∑' a, leg S (P.read X ω G a) ≤ ∑' a, ∑ z ∈ X, (if z ∈ U.sup a then leg S (P.val a ω G) else 0) := by
        refine ENNReal.tsum_le_tsum fun a => ?_
        unfold PotJ.read
        split_ifs with hd
        · simp
        · obtain ⟨z,h1,h2⟩ := Finset.not_disjoint_iff.1 hd
          refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le _) h2)
          rw [if_pos h1]
    _ = ∑ z ∈ X, ∑' a, (if z ∈ U.sup a then leg S (P.val a ω G) else 0) := Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ ≤ ∑ z ∈ X, b := Finset.sum_le_sum fun z _ => h ω G z
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

/-- the constant of one step -/
def stepC (c : Cst) (CK : ℝ) : ℝ := 16*c.Cv + 8*c.Cn + 8*c.Clow + CK
/-- the factor of one crude quotient -/
def crudeZ (c : Cst) (CK r : ℝ) : ℝ≥0∞ := er (Real.exp (stepC c CK * r^3))

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok) (hCK : 0 ≤ CK)
local notation "R" => c.Rj R₀ j
local notation "Z" => crudeZ c CK R

include hc hCK in
theorem stepC_nn : 0 ≤ stepC c CK := by
  have := hc.v; have := hc.pos; unfold stepC; linarith [this.1, this.2.1]

include hM hc th hCK in
theorem crude_le {x : ℝ} (hx : x ≤ stepC c CK) : er (Real.exp (x * R^3)) ≤ Z := by
  have := FH.R6.Rj1 hc th.h1 j
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx (by positivity)))

include hM hc th hCK in
theorem one_crude : 1 ≤ Z := by
  have h := crude_le (j := j) hM hc th hCK (stepC_nn hc hCK)
  simpa using h

section cube
variable {a : M.Pt} {Q : M.Cb} (hQ : TC M a (c.Rj R₀ j) Q) {e : M.Ext} (ha : M.adm 0 Q e) (hp : M.plain Q e) (he : Realized M Q e)
  (w0 : W.Proj 0) (p0 : P.Proj 0) (kc : KerClock ok W S δ CK (c.Rj R₀ j)) (sl : SiteLeg P S b)

include hM w0 p0 in
theorem ze_inside (G : ML M) (ω : M.Hist) : B86D.ze (insideJ W P Q G ω) = FH.R6.E0 U Q G ω := by
  have h := FH.C86Z.proj_inside w0 p0 Q G ω
  rw [hM.balg.wi0, one_mul] at h
  unfold B86D.ze FH.R6.E0
  rw [show insideJ W P Q G ω vacant = _ from h, ← ofReal_norm_eq_enorm, Complex.norm_exp]

include hM w0 p0 sl in
theorem leg_inside (G : ML M) (ω : M.Hist) :
    leg S (insideJ W P Q G ω) ≤ FH.R6.E0 U Q G ω * ((M.cells Q).card * b) + FH.R6.E0 U Q G ω * leg S (W.wi Q ω) := by
  have e0 : ‖Complex.exp ((P.on (M.cells Q) ω G) vacant)‖ₑ = FH.R6.E0 U Q G ω := by
    unfold FH.R6.E0
    rw [show (P.on (M.cells Q) ω G) vacant = U.on (M.cells Q) 0 ω G from p0.on _ _ _, ← ofReal_norm_eq_enorm, Complex.norm_exp]
  have ew : B86D.ze (W.wi Q ω) = 1 := by
    unfold B86D.ze
    rw [show W.wi Q ω vacant = M.wi Q 0 ω from w0 Q ω, hM.balg.wi0]; simp
  refine leg_mul.trans ?_
  rw [ew, one_mul, leg_exp, ze_exp, e0, mul_comm (leg S (W.wi Q ω))]
  exact add_le_add_right (mul_le_mul_left' (sl.on _ _ _) _) _

include hM hc th st hQ ha hp hCK in
theorem crude_one {G : ML M} (oG : G = ∅ ∨ ok (M.cells Q) G)
    (m1 : ∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) :
    (∫⁻ ω, 1 ∂M.ker 0 Q G e) ≤ er (Real.exp ((8*c.Cn) * R^3)) := by
  have h := FH.R6.CN.intK hM hc th st hQ ha hp G oG m1
  have hn : M.net Q e = 0 := (st.lc.C13 Q e hQ.s1 hQ.s2 ha hp).1 rfl
  have hR := FH.R6.Rj1 hc th.h1 j
  refine le_trans (lintegral_mono fun ω => ?_) (h.trans ?_)
  · rw [ENNReal.one_le_ofReal]; exact Real.one_le_exp (Nat.cast_nonneg _)
  · unfold FH.R6.KK
    rw [hn]
    have : gPow 0 0 = 1 := by simp [gPow]
    rw [this, inv_one, one_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have := FH.R6.CN.side3 hQ (by linarith : 0 ≤ R)
    nlinarith [hc.pos.1]

include hM hc th st hQ ha hp hCK w0 p0 in
theorem int_ze {G : ML M} (oG : G = ∅ ∨ ok (M.cells Q) G)
    (m1 : ∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) :
    ∫⁻ ω, B86D.ze (insideJ W P Q G ω) ∂M.ker 0 Q G e ≤ Z := by
  have h := crude_one hM hc th st hCK hQ ha hp oG m1
  calc _ ≤ ∫⁻ ω, er (Real.exp (8*c.Cv*R^3)) * 1 ∂M.ker 0 Q G e := by
        refine lintegral_mono fun ω => ?_
        rw [mul_one, ze_inside hM w0 p0]
        exact FH.R6.CN.E0_le hM hc th st hQ ω G
    _ ≤ er (Real.exp (8*c.Cv*R^3)) * er (Real.exp ((8*c.Cn) * R^3)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact mul_le_mul_left' h _
    _ = er (Real.exp ((8*c.Cv+8*c.Cn) * R^3)) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_mul]
    _ ≤ _ := crude_le hM hc th hCK (by have := hc.v; have := hc.pos.2.1; unfold stepC; linarith)

include hM hc th st hQ ha hp hCK w0 p0 he kc sl in
theorem int_leg {G : ML M} (oG : G = ∅ ∨ ok (M.cells Q) G)
    (m1 : ∀ z ∈ G, M.mcell z ∈ M.cells Q ∧ M.side Q / 6 ≤ M.depth Q (M.mcell z)) :
    ∫⁻ ω, leg S (insideJ W P Q G ω) ∂M.ker 0 Q G e ≤ Z * (b + δ) := by
  have h := crude_one hM hc th st hCK hQ ha hp oG m1
  have cv := hc.v
  have hR := FH.R6.Rj1 hc th.h1 j
  have cl := hc.pos.2.1
  have cn := hc.pos.1
  let x := er (Real.exp (8*c.Cv*R^3))
  have card : ((M.cells Q).card : ℝ≥0∞) ≤ er (Real.exp (8*c.Cv*R^3)) := by
    rw [← ENNReal.ofReal_natCast]
    refine ENNReal.ofReal_le_ofReal ((FH.R6.CN.card_le hM hc hQ th.h1).trans ?_)
    linarith [Real.add_one_le_exp (8*c.Cv*R^3)]
  calc _ ≤ ∫⁻ ω, (x * (x * b)) * 1 + x * leg S (W.wi Q ω) ∂M.ker 0 Q G e := by
        refine lintegral_mono fun ω => (leg_inside hM w0 p0 sl G ω).trans ?_
        have h0 := FH.R6.CN.E0_le hM hc th st hQ ω G
        rw [mul_one]
        exact add_le_add (mul_le_mul' h0 (mul_le_mul_right' card _)) (mul_le_mul_right' h0 _)
    _ = (x * (x * b)) * (∫⁻ ω, 1 ∂M.ker 0 Q G e) + x * ∫⁻ ω, leg S (W.wi Q ω) ∂M.ker 0 Q G e := by
        rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul _ measurable_const]
    _ ≤ (x * (x * b)) * er (Real.exp ((8*c.Cn) * R^3)) + x * (er (Real.exp (CK * R^3)) * δ) :=
        add_le_add (mul_le_mul_left' h _) (mul_le_mul_left' (kc a Q hQ e ha hp he G oG m1) _)
    _ = er (Real.exp ((16*c.Cv+8*c.Cn)*R^3)) * b + er (Real.exp ((8*c.Cv+CK)*R^3)) * δ := by
        have e1 : er (Real.exp ((16*c.Cv+8*c.Cn)*R^3)) = x * x * er (Real.exp ((8*c.Cn) * R^3)) := by
          simp only [x]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add, ← Real.exp_add]
          congr 2; ring
        have e2 : er (Real.exp ((8*c.Cv+CK)*R^3)) = x * er (Real.exp (CK * R^3)) := by
          simp only [x]
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
          congr 2; ring
        rw [e1, e2]; ring
    _ ≤ Z * b + Z * δ := by
        refine add_le_add (mul_le_mul_right' (crude_le hM hc th hCK ?_) _) (mul_le_mul_right' (crude_le hM hc th hCK ?_) _) <;> unfold stepC <;> linarith
    _ = _ := (mul_add _ _ _).symm

include hM hc th st hQ ha hp hCK he hok w0 p0 in
/-- the lower bound of the denominator -/
theorem den_low (hd : denJ W P Q e vacant = ((FH.R6.D0 0 U Q e).toReal : ℂ)) :
    denJ W P Q e vacant ≠ 0 ∧ (B86D.ze (denJ W P Q e))⁻¹ ≤ Z := by
  have cl := hc.pos.2.1
  have cn := hc.pos.1
  have cv := hc.v
  have hR := FH.R6.Rj1 hc th.h1 j
  have hD := FH.R6.CN.D0top hM hc th st hQ ha hp
  have pos := ENNReal.toReal_pos (FH.R6.CN.D0pos hM hc th st hQ ha hp he) hD
  have hn : M.net Q e = 0 := (st.lc.C13 Q e hQ.s1 hQ.s2 ha hp).1 rfl
  have low := (st.lc.C13 Q e hQ.s1 hQ.s2 ha hp).2 he
  have g1 : gPow 0 0 = 1 := by simp [gPow]
  rw [hn, g1, one_mul] at low
  have ez : B86D.ze (denJ W P Q e) = FH.R6.D0 0 U Q e := by
    unfold B86D.ze
    rw [hd, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg pos.le, ENNReal.ofReal_toReal hD]
  refine ⟨by rw [hd]; exact_mod_cast pos.ne', ?_⟩
  rw [ez]
  refine (ENNReal.inv_le_inv.2 (show _ ≤ FH.R6.D0 0 U Q e from low)).trans ?_
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg]
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (?_ : _ ≤ (8*c.Clow)*R^3))).trans (crude_le hM hc th hCK (by unfold stepC; linarith))
  have := FH.R6.CN.side3 hQ (by linarith : 0 ≤ R)
  nlinarith
end cube

/-! ### one trial -/

/-- **the clock of one label** with the allowance x and the density δ' -/
structure LabClock (S : Finset α) (κ : ℝ) (x : ℝ≥0∞) (K : LabelJ α L) : Prop where
  ex : ∃ φ : L.Θ₀ → ℝ≥0∞, Measurable φ ∧ ∫⁻ θ, φ θ ∂L.π₀ ≤ x ∧
    ∀ᵐ θ ∂L.π₀, ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G,
      leg S (K.val ω G θ s) ≤ φ θ * er (Real.exp (-((κ-1)*M.kE (L.marks θ))))

theorem LabClock.mono {κ : ℝ} {x y : ℝ≥0∞} (h : LabClock S κ x K) (hxy : x ≤ y) : LabClock S κ y K := by
  obtain ⟨φ,h1,h2,h3⟩ := h.ex
  exact ⟨φ,h1,h2.trans hxy,h3⟩

/-- the constant term of a label -/
theorem lab_ze {κ d : ℝ} (hd : 0 ≤ d) (hL : Ok5 mG agree κ d L) (h0 : K.Proj 0) :
    ∀ᵐ θ ∂L.π₀, ∀ s : L.Smp, (∀ i, TCl (L.x i) (L.r i) (s i)) → ∀ ω G,
      B86D.ze (K.val ω G θ s) ≤ er (L.A * Real.exp (-(κ*M.kE (L.marks θ)))) := by
  obtain ⟨gd,h1,-,h3⟩ := hL.gd
  refine h1.mono fun θ hθ s hs ω G => ?_
  unfold B86D.ze
  rw [show K.val ω G θ s vacant = L.f ω G θ s 0 from h0 ω G θ s, ← ofReal_norm_eq_enorm]
  refine ENNReal.ofReal_le_ofReal (((h3 θ hθ s hs).2.1 ω G 0 (by simpa using hd)).trans ?_)
  exact mul_le_of_le_one_right (mul_nonneg hL.A0 (Real.exp_pos _).le) (FH.R6.ind01 L ω G s).2

theorem earlier_le {n : ℕ} (q : Tr M n) (i : Fin n) (ω : M.Hist) (G : ML M) : ‖earlier q i ω G‖ₑ ≤ 1 := by
  unfold earlier
  rw [← ofReal_norm_eq_enorm, norm_prod, ENNReal.ofReal_le_one]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun l _ => ?_
  rw [Complex.norm_real]
  rcases FH.R6.I01 (g:=0) (q.2 l) ω G with h | h <;> rw [h] <;> norm_num

variable (hE : FH.R6.CN.El mG ok agree c R₀ j L) (hl : Legal ok K) (h0 : K.Proj 0)
  (w0 : W.Proj 0) (p0 : P.Proj 0) (kc : KerClock ok W S δ CK (c.Rj R₀ j)) (sl : SiteLeg P S b)

include hM hc th st hok hCK hE hl h0 w0 p0 in
set_option maxHeartbeats 1000000 in
theorem num_ze {n : ℕ} {q : Tr M n} (hq : TCl L.anchor R q) (i : Fin n) {e : M.Ext} (ha : M.adm 0 (q.2 i) e) (hp : M.plain (q.2 i) e) :
    B86D.ze (numJ W P K q i e) ≤ Z * er L.A := by
  haveI := FH.R6.pi_prob hE.o
  haveI := hE.o.prob
  haveI := fun i => (hE.o.tri i).1
  have hκ : 1 ≤ c.κ := by linarith [hc.k, le_max_right c.Ccl 0]
  have hz := lab_ze (FH.R6.del0 hc th.h1 j).le hE.o h0
  have good : ∀ᵐ t ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))),
      ∀ i, TCl (L.x i) (L.r i) (t i) := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) i).ae (hE.o.tri i).2
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := L.π₀) (ν := Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i)))).ae hz
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := L.π₀) (ν := Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i)))).ae good
  refine (ze_intJ L.π _ (g := fun _ => Z * er L.A) ?_).trans (by rw [lintegral_const, measure_univ, mul_one])
  unfold Label.π
  filter_upwards [h1,h2] with θ a t
  by_cases hn : ∃ ω G, K.val ω G θ.1 θ.2 ≠ 0
  · obtain ⟨ω',G',hn⟩ := hn
    have oG : ok (M.cells (q.2 i)) (L.marks θ.1) := hok.mono _ _ _ (fun z hz => ((hq i).deep z (hE.S hz)).1) (hl _ _ _ _ hn).1
    have m1 : ∀ z ∈ L.marks θ.1, M.mcell z ∈ M.cells (q.2 i) ∧ M.side (q.2 i) / 6 ≤ M.depth (q.2 i) (M.mcell z) :=
      fun z hz => (hq i).deep _ (hE.S (hE.o.inside θ.1 z hz))
    refine (ze_intJ (M.ker 0 (q.2 i) (L.marks θ.1) e) _ (g := fun ω => B86D.ze (insideJ W P (q.2 i) (L.marks θ.1) ω) * er L.A) (ae_of_all _ fun ω => ?_)).trans ?_
    · unfold markedJ
      rw [ze_mul, ze_mul, ze_base]
      refine (mul_le_mul' (mul_le_mul_left' (a θ.2 t ω _) _) (earlier_le q i ω _)).trans ?_
      rw [mul_one]
      refine mul_le_mul_left' (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hE.o.A0 (Real.exp_le_one_iff.2 ?_))) _
      have : (0:ℝ) ≤ M.kE (L.marks θ.1) := Nat.cast_nonneg _
      nlinarith
    · rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_right' (int_ze hM hc th st hCK (hq i) ha hp w0 p0 (.inr oG) m1) _
  · push_neg at hn
    have : innerNumJ W P K q i e θ = 0 := by
      unfold innerNumJ markedJ intJ
      funext u
      simp [hn]
    rw [this, ze_zero]; exact zero_le _

include hM hc th st hok hCK hE hl h0 w0 p0 kc sl in
set_option maxHeartbeats 1000000 in
theorem num_leg {x : ℝ≥0∞} (lc : LabClock S c.κ x K) {n : ℕ} {q : Tr M n} (hq : TCl L.anchor R q) (i : Fin n) {e : M.Ext}
    (ha : M.adm 0 (q.2 i) e) (hp : M.plain (q.2 i) e) (he : Realized M (q.2 i) e) :
    leg S (numJ W P K q i e) ≤ Z * (x + er L.A * (b + δ)) := by
  haveI := FH.R6.pi_prob hE.o
  haveI := hE.o.prob
  haveI := fun i => (hE.o.tri i).1
  have hκ : 1 ≤ c.κ := by linarith [hc.k, le_max_right c.Ccl 0]
  obtain ⟨φ,mφ,hφ,lφ⟩ := lc.ex
  have hz := lab_ze (FH.R6.del0 hc th.h1 j).le hE.o h0
  have good : ∀ᵐ t ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))),
      ∀ i, TCl (L.x i) (L.r i) (t i) := ae_all_iff.2 fun i =>
    (Measure.quasiMeasurePreserving_eval (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) i).ae (hE.o.tri i).2
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := L.π₀) (ν := Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i)))).ae (hz.and lφ)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := L.π₀) (ν := Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i)))).ae good
  have one : ∀ {y : ℝ} (θ : L.Θ₀), 0 ≤ y → er (Real.exp (-(y*M.kE (L.marks θ)))) ≤ 1 := fun {y} θ hy => by
    rw [ENNReal.ofReal_le_one]
    exact Real.exp_le_one_iff.2 (by have : (0:ℝ) ≤ M.kE (L.marks θ) := Nat.cast_nonneg _; nlinarith)
  refine (leg_intJ L.π _ (g := fun θ => Z * φ θ.1 + Z * (b + δ) * er L.A) ?_).trans ?_
  · unfold Label.π
    filter_upwards [h1,h2] with θ a t
    by_cases hn : ∃ ω G, K.val ω G θ.1 θ.2 ≠ 0
    · obtain ⟨ω',G',hn⟩ := hn
      have oG : ok (M.cells (q.2 i)) (L.marks θ.1) := hok.mono _ _ _ (fun z hz => ((hq i).deep z (hE.S hz)).1) (hl _ _ _ _ hn).1
      have m1 : ∀ z ∈ L.marks θ.1, M.mcell z ∈ M.cells (q.2 i) ∧ M.side (q.2 i) / 6 ≤ M.depth (q.2 i) (M.mcell z) :=
        fun z hz => (hq i).deep _ (hE.S (hE.o.inside θ.1 z hz))
      have mz : Measurable fun ω => B86D.ze (insideJ W P (q.2 i) (L.marks θ.1) ω) := by
        simp only [ze_inside hM w0 p0]
        exact FH.R6.CN.E0m hM st _
      refine (leg_intJ (M.ker 0 (q.2 i) (L.marks θ.1) e) _ (g := fun ω => B86D.ze (insideJ W P (q.2 i) (L.marks θ.1) ω) * φ θ.1 +
        leg S (insideJ W P (q.2 i) (L.marks θ.1) ω) * er L.A) (ae_of_all _ fun ω => ?_)).trans ?_
      · unfold markedJ
        refine leg_mul.trans ?_
        rw [leg_base, mul_zero, zero_add, ze_base]
        refine (mul_le_mul_left' (earlier_le q i ω _) _).trans ?_
        rw [mul_one]
        refine leg_mul.trans (add_le_add (mul_le_mul_left' ((a.2 θ.2 t ω _).trans ?_) _) (mul_le_mul_left' ((a.1 θ.2 t ω _).trans ?_) _))
        · exact mul_le_of_le_one_right' (one θ.1 (by linarith))
        · rw [ENNReal.ofReal_mul hE.o.A0]
          exact mul_le_of_le_one_right' (one θ.1 (by linarith))
      · rw [lintegral_add_left (mz.mul_const _), lintegral_mul_const _ mz, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        exact add_le_add (mul_le_mul_right' (int_ze hM hc th st hCK (hq i) ha hp w0 p0 (.inr oG) m1) _)
          (mul_le_mul_right' (int_leg hM hc th st hCK (hq i) ha hp he w0 p0 kc sl (.inr oG) m1) _)
    · push_neg at hn
      have : innerNumJ W P K q i e θ = 0 := by
        unfold innerNumJ markedJ intJ
        funext u
        simp [hn]
      rw [this, leg_zero]; exact zero_le _
  · have mg : Measurable fun θ : L.Θ => Z * φ θ.1 := (mφ.comp measurable_fst).const_mul _
    rw [lintegral_add_left mg, lintegral_const, measure_univ, mul_one, lintegral_const_mul _ (show Measurable fun θ : L.Θ => φ θ.1 from mφ.comp measurable_fst)]
    have e1 : ∫⁻ θ : L.Θ, φ θ.1 ∂L.π = ∫⁻ θ, φ θ ∂L.π₀ := by
      unfold Label.π
      rw [lintegral_prod _ (show Measurable fun θ : L.Θ => φ θ.1 from mφ.comp measurable_fst).aemeasurable]
      simp
    rw [e1, mul_add Z x]
    refine add_le_add (mul_le_mul_left' hφ _) (le_of_eq (by ring))

/-- the constant term of the denominator is the scalar partition function; part of group A of H.13 (modules W13_*, W13L_*)'s `CubeReady` chain -/
def DenZ (W : InnerJ α M) (P : PotJ α U) (Q : M.Cb) (e : M.Ext) : Prop := denJ W P Q e vacant = ((FH.R6.D0 0 U Q e).toReal : ℂ)

include hM st w0 p0 in
theorem denZ (Q : M.Cb) (e : M.Ext) : DenZ W P Q e := by
  unfold DenZ
  have h := FH.C86Z.proj_den w0 p0 Q e
  refine (show denJ W P Q e vacant = _ from h).trans ?_
  unfold Dint
  have re : ∀ ω, M.wi Q 0 ω * Complex.exp (U.on (M.cells Q) 0 ω ∅) = ((Real.exp (U.on (M.cells Q) 0 ω ∅).re : ℝ) : ℂ) := by
    intro ω
    rw [hM.balg.wi0, one_mul, Complex.ofReal_exp]
    have hz := FH.R6.on_real st.pot (M.cells Q) ω ∅ 0
    simp only [Pi.zero_apply, Complex.ofReal_zero] at hz
    exact congrArg Complex.exp (Complex.ext rfl hz)
  simp only [re]
  rw [integral_complex_ofReal]
  congr 1
  have m : Measurable fun ω => Real.exp (U.on (M.cells Q) 0 ω ∅).re :=
    Real.measurable_exp.comp (Complex.measurable_re.comp
      ((on_meas hM st.pot (M.cells Q) 0).comp (measurable_id.prodMk measurable_const)))
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) m.aestronglyMeasurable

include hM hc th st hok hCK hE hl h0 w0 p0 kc sl in
/-- **(H15) for one trial**, off the exclusion -/
theorem trial_leg {x : ℝ≥0∞} (lc : LabClock S c.κ x K) {n : ℕ} {q : Tr M n} (hq : TCl L.anchor R q) (i : Fin n) (ω : M.Hist) (G : ML M)
    (hG : ¬ M.has (M.B L.anchor (4*R)) G) :
    leg S (trialJ W P K q i ω G) ≤ Z^4 * (x + 2 * (er L.A * (b + δ))) ∧ B86D.ze (trialJ W P K q i ω G) ≤ Z^2 * er L.A := by
  have hp := FH.R6.CN.plainQ hM hc th (hq i) hG ω
  have he : Realized M (q.2 i) (M.ext (q.2 i) ω G) := ⟨ω,G,rfl⟩
  have z1 := one_crude (j := j) hM hc th hCK
  have low := fun ha => den_low (P := P) hM hc th st hok hCK (hq i) ha hp he w0 p0 (denZ hM st w0 p0 _ _)
  unfold trialJ
  dsimp only
  constructor
  · refine (leg_ratio _ _ _ fun ha => (low ha).1).trans ?_
    split_ifs with ha
    · have hD := (low ha).2
      have hN := num_leg hM hc th st hok hCK hE hl h0 w0 p0 kc sl lc hq i ha hp he
      have hN0 := num_ze hM hc th st hok hCK hE hl h0 w0 p0 hq i ha hp
      have hd : leg S (denJ W P (q.2 i) (M.ext (q.2 i) ω G)) ≤ Z * (b + δ) :=
        (leg_intJ _ _ (ae_of_all _ fun _ => le_rfl)).trans
          (int_leg hM hc th st hCK (hq i) ha hp he w0 p0 kc sl (.inl rfl) (by simp))
      calc _ ≤ Z * (x + er L.A * (b + δ)) * Z + Z * er L.A * (Z * (b + δ) * Z * Z) :=
            add_le_add (mul_le_mul' hN hD) (mul_le_mul' hN0 (mul_le_mul' (mul_le_mul' hd hD) hD))
        _ = Z^2 * (x + er L.A * (b + δ)) + Z^4 * (er L.A * (b + δ)) := by ring
        _ ≤ Z^4 * (x + er L.A * (b + δ)) + Z^4 * (er L.A * (b + δ)) :=
            add_le_add_right (mul_le_mul_right' (pow_le_pow_right₀ z1 (by norm_num)) _) _
        _ = _ := by ring
    · exact zero_le _
  · rw [ze_ratio _ _ _ fun ha => (low ha).1]
    split_ifs with ha
    · calc _ ≤ Z * er L.A * Z := mul_le_mul' (num_ze hM hc th st hok hCK hE hl h0 w0 p0 hq i ha hp) (low ha).2
        _ = _ := by ring
    · exact zero_le _

#print axioms trial_leg
end FH.B86T

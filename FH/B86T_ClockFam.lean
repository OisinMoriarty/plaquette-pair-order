/-
FH.B86T_ClockFam. One stage of the clock recursion, second half: the five kinds of new labels, and the step
Λ_{j+1} = Λ_j exp(C R_j³) of (H14).
-/
import FH.B86T_ClockSum
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86T
open Classical FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B FH.B86D
open FH.C86Z (InnerJ PotJ LabelJ FamJ trialJ triesJ correctionJ earlier excludeJ sumJ intJ newPotJ resJ chooseJ particleJ clusterJ
  failedJ trueResJ dumResJ newFamJ)
open FH.W13 (Jet Legal)
open FH.W13.Slot (vacant)
open FH.B86A (re next psize pconv)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] {S : Finset α}
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ CK : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M 0} {L L' : Label M 0} {δ x y : ℝ≥0∞} {B : F.ι → ℝ} {Λ : ℝ}
  {W : InnerJ α M} {P : PotJ α U} {f : FamJ α F} {K : LabelJ α L} {K' : LabelJ α L'}

theorem LabClock.choose {p : Prop} [d : Decidable p] {κ : ℝ} (h : p → LabClock S κ x K) (h' : ¬p → LabClock S κ x K') :
    LabClock S κ x (chooseJ p K K') := by
  cases d with
  | isTrue hp => exact h hp
  | isFalse hp => exact h' hp

/-- growth constant of one stage -/
def growC (c : Cst) (CK : ℝ) : ℝ := 2*corC c CK + resC c CK + 729*c.Cv + 2

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok) (hCK : 0 ≤ CK)
  (hl : ∀ a, Legal ok (f.lab a)) (h0 : f.Proj 0) (w0 : W.Proj 0) (p0 : P.Proj 0)
  (kc : KerClock ok W S δ CK (c.Rj R₀ j)) (k : Clk S δ c R₀ j P f B Λ) (h4 : 69984 * c.Cv^2 ≤ c.C4)
local notation "R" => c.Rj R₀ j

theorem weight_one {κ : ℝ} (hκ : 1 ≤ κ) (n : ℕ) : er (Real.exp (-((κ-1)*(n:ℝ)))) ≤ 1 := by
  rw [ENNReal.ofReal_le_one]
  exact Real.exp_le_one_iff.2 (by have : (0:ℝ) ≤ n := Nat.cast_nonneg _; nlinarith)

theorem weight_le {κ A B : ℝ} (hA : 0 ≤ A) (h : A ≤ B) (n : ℕ) :
    er (A * Real.exp (-(κ*(n:ℝ)))) ≤ er B * er (Real.exp (-((κ-1)*(n:ℝ)))) := by
  rw [← ENNReal.ofReal_mul (hA.trans h)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul h (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (hA.trans h))
  have : (0:ℝ) ≤ n := Nat.cast_nonneg _
  nlinarith

include hc in
theorem kap : 1 ≤ c.κ := by linarith [hc.k, le_max_right c.Ccl 0]

include hc hCK in
theorem corC_nn : 0 ≤ corC c CK ∧ 0 ≤ resC c CK ∧ corC c CK ≤ resC c CK := by
  have := stepC_nn hc hCK
  have := hc.c0.1
  have h : 0 ≤ corC c CK := by unfold corC; linarith
  refine ⟨h,?_,?_⟩ <;> unfold resC <;> nlinarith [sq_nonneg c.Cv]

/-- the sizes after one correction -/
def Lam1 (c : Cst) (R₀ CK : ℝ) (j : ℕ) (Λ : ℝ) : ℝ := Λ * Real.exp (corC c CK * c.Rj R₀ j ^ 3)

include hM hc th hCK k in
theorem lam1_ge : Λ ≤ Lam1 c R₀ CK j Λ := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  have := (corC_nn hc hCK).1
  exact le_mul_of_one_le_right (zero_le_one.trans k.one) (Real.one_le_exp (by positivity))

include hM hc th st in
theorem bk_nn (hb : ∀ a, 0 ≤ B a) (a) : 0 ≤ ((re F B).lab a).book c.c₀ := FH.R6.CN.book0 (L := (re F B).lab a) (hb a) _

include hM hc th st hok hCK hl h0 w0 p0 kc k in
theorem part_clock (p : Particle F (2^j)) :
    LabClock S c.κ (er ((p.asLabel U F R (2^j) c.c₀).m * psize F U B R (2^j) c.c₀ p * Lam1 c R₀ CK j Λ) * δ)
      (particleJ W P f R (2^j) c.c₀ p) := by
  have b0 := B0 hM hc th st k
  have l1 := lam1_ge hM hc th hCK k
  have r1 := FH.R6.Rj1 hc th.h1 j
  cases p with
  | inl a =>
    refine (k.lab a).mono (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
    exact mul_le_mul_of_nonneg_left l1 (mul_nonneg (Nat.cast_nonneg _) (b0 a))
  | inr a =>
    refine ⟨⟨fun _ => er (((re F B).lab a.1).book c.c₀ * Λ * Real.exp (corC c CK * R^3)) * δ,measurable_const,?_,?_⟩⟩
    · change ∫⁻ θ : Unit, _ ∂Measure.dirac () ≤ er (((F.lab a.1).m:ℝ) * (6*R^6*((re F B).lab a.1).book c.c₀) * Lam1 c R₀ CK j Λ) * δ
      rw [lintegral_const, measure_univ, mul_one]
      refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
      have k0 := bk_nn hM hc th st b0 a.1
      have m1 : (1:ℝ) ≤ (F.lab a.1).m := by exact_mod_cast (st.lab a.1).1.m1
      have r6 : 1 ≤ R^6 := one_le_pow₀ r1
      have l0 : 0 ≤ Lam1 c R₀ CK j Λ := (zero_le_one.trans k.one).trans l1
      have e : ((re F B).lab a.1).book c.c₀ * Λ * Real.exp (corC c CK * R^3) = ((re F B).lab a.1).book c.c₀ * Lam1 c R₀ CK j Λ := by
        unfold Lam1; ring
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ l0
      calc _ ≤ 6*R^6*((re F B).lab a.1).book c.c₀ := le_mul_of_one_le_left k0 (by linarith)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) m1
    · refine ae_of_all _ fun θ t _ ω G => ?_
      change leg S (-correctionJ W P (f.lab a.1) R ω G) ≤ _ * er (Real.exp (-((c.κ-1)*((M.kE ∅ : ℕ):ℝ))))
      rw [hM.balg.k0, leg_neg]
      simpa using cor_leg hM hc th st hok hCK hl h0 w0 p0 kc k a.2 ω G

include hM hc th st hok k h0 w0 p0 in
theorem part_ze (p : Particle F (2^j)) : ∀ᵐ θ ∂(p.asLabel U F R (2^j) c.c₀).π₀, ∀ s : (p.asLabel U F R (2^j) c.c₀).Smp,
    (∀ i, TCl ((p.asLabel U F R (2^j) c.c₀).x i) ((p.asLabel U F R (2^j) c.c₀).r i) (s i)) → ∀ ω G,
      B86D.ze ((particleJ W P f R (2^j) c.c₀ p).val ω G θ s) ≤
        er (psize F U B R (2^j) c.c₀ p) * er (Real.exp (-((c.κ-1)*M.kE ((p.asLabel U F R (2^j) c.c₀).marks θ)))) := by
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  have hs := FH.B86A.psize_le (U := U) (c₀ := c.c₀) (fun a => (st.lab a).1.A0) k.le hR p
  exact (lab_ze (FH.R6.del0 hc th.h1 (j+1)).le (FH.R6.CN.part_ok hM hc th hok st p)
    (FH.C86Z.proj_particle w0 p0 h0 R (2^j) c.c₀ p)).mono fun θ h s hs' ω G => (h s hs' ω G).trans (weight_le hs.1 hs.2 _)

include hM hc th st hok hCK hl h0 w0 p0 kc k in
set_option maxHeartbeats 1600000 in
theorem cluster_clock (cl : CIx F R (2^j)) :
    LabClock S c.κ (er ((cluster U F R (2^j) c.c₀ cl).m * ((cl.1.1.factorial:ℝ)⁻¹ * ∏ i, psize F U B R (2^j) c.c₀ (cl.1.2 i)) *
      Lam1 c R₀ CK j Λ) * δ) (clusterJ W P f R (2^j) c.c₀ cl) := by
  let p := cl.1.2
  let Q := fun i => (p i).asLabel U F R (2^j) c.c₀
  let s := fun i => psize F U B R (2^j) c.c₀ (p i)
  have hR := (FH.R6.Rj0 hc th.h1 j).le
  have s0 : ∀ i, 0 ≤ s i := fun i => by
    have := FH.B86A.psize_le (U := U) (c₀ := c.c₀) (fun a => (st.lab a).1.A0) k.le hR (p i)
    exact this.1.trans this.2
  have l0 : 0 ≤ Lam1 c R₀ CK j Λ := (zero_le_one.trans k.one).trans (lam1_ge hM hc th hCK k)
  haveI : ∀ i, IsProbabilityMeasure (Q i).π₀ := fun i => (FH.R6.CN.part_ok hM hc th hok st (p i)).prob
  choose φ mφ hφ lφ using fun i => (part_clock hM hc th st hok hCK hl h0 w0 p0 kc k (p i)).ex
  have zφ := fun i => part_ze hM hc th st hok h0 w0 p0 k (p i)
  let w := er ((cl.1.1.factorial:ℝ)⁻¹)
  have mi : ∀ i, Measurable fun θ : (∀ i, (Q i).Θ₀) => φ i (θ i) := fun i => (mφ i).comp (measurable_pi_apply i)
  refine ⟨⟨fun θ => w * ∑ i, φ i (θ i) * ∏ l ∈ Finset.univ.erase i, er (s l),
    (Finset.measurable_sum _ fun i _ => (mi i).mul_const _).const_mul _,?_,?_⟩⟩
  · change ∫⁻ θ, w * ∑ i, φ i (θ i) * ∏ l ∈ Finset.univ.erase i, er (s l) ∂Measure.pi (fun i => (Q i).π₀) ≤ _
    rw [lintegral_const_mul _ (Finset.measurable_sum _ fun i _ => (mi i).mul_const _),
      lintegral_finset_sum _ fun i _ => (mi i).mul_const _]
    have e1 : ∀ i, ∫⁻ θ, φ i (θ i) * ∏ l ∈ Finset.univ.erase i, er (s l) ∂Measure.pi (fun i => (Q i).π₀) ≤
        er ((Q i).m) * (∏ l, er (s l)) * er (Lam1 c R₀ CK j Λ) * δ := by
      intro i
      rw [lintegral_mul_const _ (mi i)]
      have e2 : ∫⁻ θ, φ i (θ i) ∂Measure.pi (fun i => (Q i).π₀) = ∫⁻ t, φ i t ∂(Q i).π₀ :=
        (measurePreserving_eval (fun i => (Q i).π₀) i).lintegral_comp (mφ i)
      rw [e2]
      refine (mul_le_mul_right' (hφ i) _).trans (le_of_eq ?_)
      rw [← Finset.mul_prod_erase Finset.univ (fun l => er (s l)) (Finset.mem_univ i),
        ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (s0 i)), ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      ring
    refine (mul_le_mul_left' (Finset.sum_le_sum fun i _ => e1 i) _).trans (le_of_eq ?_)
    rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun i _ => Nat.cast_nonneg _,
      ← ENNReal.ofReal_prod_of_nonneg fun i _ => s0 i]
    have e3 : ((cluster U F R (2^j) c.c₀ cl).m : ℝ) = ∑ i, ((Q i).m : ℝ) := by
      rw [← Nat.cast_sum]; rfl
    have pn : 0 ≤ ∏ i, s i := Finset.prod_nonneg fun i _ => s0 i
    have mn : 0 ≤ ∑ i, ((Q i).m : ℝ) := Finset.sum_nonneg fun i _ => Nat.cast_nonneg _
    rw [e3, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul mn, ENNReal.ofReal_mul (by positivity)]
    change er _ * (_ * er (∏ i, s i) * _ * δ) = _
    ring
  · have ae : ∀ᵐ θ ∂Measure.pi (fun i => (Q i).π₀), ∀ i, (∀ t : (Q i).Smp, (∀ l, TCl ((Q i).x l) ((Q i).r l) (t l)) → ∀ ω G,
        leg S ((particleJ W P f R (2^j) c.c₀ (p i)).val ω G (θ i) t) ≤ φ i (θ i) * er (Real.exp (-((c.κ-1)*M.kE ((Q i).marks (θ i)))))) ∧
        (∀ t : (Q i).Smp, (∀ l, TCl ((Q i).x l) ((Q i).r l) (t l)) → ∀ ω G,
        B86D.ze ((particleJ W P f R (2^j) c.c₀ (p i)).val ω G (θ i) t) ≤ er (s i) * er (Real.exp (-((c.κ-1)*M.kE ((Q i).marks (θ i)))))) :=
      ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => (Q i).π₀) i).ae ((lφ i).and (zφ i))
    change ∀ᵐ θ ∂Measure.pi (fun i => (Q i).π₀), _
    refine ae.mono fun θ hθ t ht ω G => ?_
    change leg S (Jet.base (cl.1.1.factorial:ℂ)⁻¹ *
        ∏ i, (particleJ W P f R (2^j) c.c₀ (p i)).val ω G (θ i) (fun l => t ⟨i,l⟩)) ≤
      (w * ∑ i, φ i (θ i) * ∏ l ∈ Finset.univ.erase i, er (s l)) * er (Real.exp (-((c.κ-1)*M.kE (Finset.univ.biUnion fun i => (Q i).marks (θ i)))))
    let v := fun i => er (Real.exp (-((c.κ-1)*M.kE ((Q i).marks (θ i)))))
    have ev : er (Real.exp (-((c.κ-1)*M.kE (Finset.univ.biUnion fun i => (Q i).marks (θ i))))) = ∏ i, v i := by
      rw [FH.R6.CN.kE_union hM.balg _ (FH.W13.orig_marks st cl θ), Nat.cast_sum, Finset.mul_sum, ← Finset.sum_neg_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ => (Real.exp_pos _).le]
    have ew : ‖((cl.1.1.factorial:ℂ))⁻¹‖ₑ = w := by
      rw [← ofReal_norm_eq_enorm]; congr 1; simp
    rw [leg_base_mul, ew, ev, mul_assoc]
    refine mul_le_mul_left' ((leg_prod _ _).trans ?_) _
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 := (hθ i).1 (fun l => t ⟨i,l⟩) (fun l => ht ⟨i,l⟩) ω G
    have h2 : ∏ l ∈ Finset.univ.erase i, B86D.ze ((particleJ W P f R (2^j) c.c₀ (p l)).val ω G (θ l) (fun m => t ⟨l,m⟩)) ≤
        ∏ l ∈ Finset.univ.erase i, (er (s l) * v l) :=
      Finset.prod_le_prod' fun l _ => (hθ l).2 (fun m => t ⟨l,m⟩) (fun m => ht ⟨l,m⟩) ω G
    refine (mul_le_mul' h1 h2).trans (le_of_eq ?_)
    rw [Finset.prod_mul_distrib, ← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ i)]
    ring

/-- the law of the flags is carried by good lists -/
theorem good_ae {κ d : ℝ} (hL : Ok5 mG agree κ d L) : ∀ᵐ t ∂Measure.pi (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))),
    ∀ i, TCl (L.x i) (L.r i) (t i) := by
  haveI := fun i => (hL.tri i).1
  exact ae_all_iff.2 fun i => (Measure.quasiMeasurePreserving_eval (fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) i).ae (hL.tri i).2

theorem failed_clock {κ d : ℝ} (hL : Ok5 mG agree κ d L) {κ' : ℝ} (h : LabClock S κ' x K) (r : ℝ) (u : ℕ) :
    LabClock S κ' x (failedJ r u K) := by
  haveI := fun i => (hL.tri i).1
  haveI := hL.prob
  obtain ⟨φ,mφ,hφ,lφ⟩ := h.ex
  refine ⟨⟨fun θ => φ θ.1,mφ.comp measurable_fst,?_,?_⟩⟩
  · change ∫⁻ θ : L.Θ, φ θ.1 ∂L.π₀.prod _ ≤ x
    rw [lintegral_prod _ (show Measurable fun θ : L.Θ => φ θ.1 from mφ.comp measurable_fst).aemeasurable]
    simpa using hφ
  · have h1 := Measure.quasiMeasurePreserving_fst (μ := L.π₀)
      (ν := Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) |>.ae lφ
    have h2 := Measure.quasiMeasurePreserving_snd (μ := L.π₀)
      (ν := Measure.pi fun i => M.trLaw (L.x i) (L.r i) (M.nT 0 (L.r i))) |>.ae (good_ae hL)
    change ∀ᵐ θ ∂(L.π₀.prod _), _
    filter_upwards [h1,h2] with θ a b t _ ω G
    change leg S (K.val ω G θ.1 θ.2 * Jet.base (M.fail 0 (t ()) ω G : ℂ)) ≤ φ θ.1 * er (Real.exp (-((κ'-1)*M.kE (L.marks θ.1))))
    refine leg_mul.trans ?_
    rw [leg_base, mul_zero, zero_add, ze_base]
    refine (mul_le_of_le_one_right' ?_).trans (a θ.2 b ω G)
    rw [← ofReal_norm_eq_enorm, ENNReal.ofReal_le_one, Complex.norm_real]
    rcases FH.R6.fail01 (g:=0) (t ()) ω G with h | h <;> rw [h] <;> norm_num

/-- the chosen trial: the coefficients of the residuals sum to at most one -/
theorem pick_le {n : ℕ} (q : Tr M n) (ω : M.Hist) (G : ML M) : ∑ i, ‖(M.I 0 (q.2 i) ω G : ℂ) * earlier q i ω G‖ₑ ≤ 1 := by
  have I0 (i) : 0 ≤ M.I 0 (q.2 i) ω G * ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I 0 (q.2 l) ω G) := by
    refine mul_nonneg ?_ (Finset.prod_nonneg fun l _ => ?_)
    · rcases FH.R6.I01 (g:=0) (q.2 i) ω G with h | h <;> rw [h] <;> norm_num
    · rcases FH.R6.I01 (g:=0) (q.2 l) ω G with h | h <;> rw [h] <;> norm_num
  have ee (i) : ‖(M.I 0 (q.2 i) ω G : ℂ) * earlier q i ω G‖ₑ =
      er (M.I 0 (q.2 i) ω G * ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I 0 (q.2 l) ω G)) := by
    have : (M.I 0 (q.2 i) ω G : ℂ) * earlier q i ω G =
        ((M.I 0 (q.2 i) ω G * ∏ l ∈ Finset.univ.filter (· < i), (1 - M.I 0 (q.2 l) ω G) : ℝ) : ℂ) := by
      unfold earlier; push_cast; rfl
    rw [this, ← ofReal_norm_eq_enorm, Complex.norm_real, Real.norm_of_nonneg (I0 i)]
  simp only [ee]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => I0 i, ENNReal.ofReal_le_one]
  exact FH.R5.first_le _ fun i => FH.R6.I01 _ _ _

include hM hc th st hok hCK hl h0 w0 p0 kc k h4 in
theorem true_clock (a : {a // Elig (2^j) (F.lab a)}) :
    LabClock S c.κ (er ((F.lab a.1).m * B a.1 * Λ) * δ * er (c.eps R₀ j) + er (B a.1) * (er (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3)) * δ))
      (trueResJ W P f R (2^j) j (c.eps R₀ j) (f.lab a.1)) := by
  have hL := (st.lab a.1).1
  have hκ := kap hc
  haveI := hL.prob
  obtain ⟨hp,ht⟩ := FH.R6.CN.tr_ok hM hc th st (F.lab a.1).anchor (M.nT 0 R)
  obtain ⟨φ,mφ,hφ,lφ⟩ := (k.lab a.1).ex
  let E := er (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3)) * δ
  refine ⟨⟨fun θ => φ θ.1 * er (c.eps R₀ j) + er (B a.1) * E,((mφ.comp measurable_fst).mul_const _).add_const _,?_,?_⟩⟩
  · change ∫⁻ θ : (F.lab a.1).Θ₀ × Tr M (M.nT 0 R), (φ θ.1 * er (c.eps R₀ j) + er (B a.1) * E) ∂(F.lab a.1).π₀.prod _ ≤ _
    have m1 : Measurable fun θ : (F.lab a.1).Θ₀ × Tr M (M.nT 0 R) => φ θ.1 := mφ.comp measurable_fst
    rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one, lintegral_mul_const _ m1,
      lintegral_prod _ m1.aemeasurable]
    refine add_le_add_right (mul_le_mul_right' ?_ _) _
    simpa using hφ
  · have h1 := (Measure.quasiMeasurePreserving_fst (μ := (F.lab a.1).π₀) (ν := M.trLaw (F.lab a.1).anchor R (M.nT 0 R))).ae
      (lφ.and (lab_ze (FH.R6.del0 hc th.h1 j).le hL (h0 a.1)))
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := (F.lab a.1).π₀) (ν := M.trLaw (F.lab a.1).anchor R (M.nT 0 R))).ae ht
    change ∀ᵐ θ ∂((F.lab a.1).π₀.prod _), _
    filter_upwards [h1,h2] with θ u v t ht' ω G
    change leg S ((f.lab a.1).val ω G θ.1 t * ∑ i, Jet.base ((M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G) *
      resJ W P f R (2^j) j (θ.2.2 i) ω G) ≤ (φ θ.1 * er (c.eps R₀ j) + er (B a.1) * E) * er (Real.exp (-((c.κ-1)*M.kE ((F.lab a.1).marks θ.1))))
    have H := fun i => res_leg hM hc th st hok hCK hl h0 w0 p0 kc k h4 (v i) ω G
    have s1 : leg S (∑ i, Jet.base ((M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G) * resJ W P f R (2^j) j (θ.2.2 i) ω G) ≤ E := by
      refine (leg_finset _ _).trans ?_
      calc _ ≤ ∑ i, ‖(M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G‖ₑ * E := Finset.sum_le_sum fun i _ => by
            rw [leg_base_mul]; exact mul_le_mul_left' (H i).1 _
        _ ≤ 1 * E := by rw [← Finset.sum_mul]; exact mul_le_mul_right' (pick_le _ _ _) _
        _ = E := one_mul _
    have s2 : B86D.ze (∑ i, Jet.base ((M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G) * resJ W P f R (2^j) j (θ.2.2 i) ω G) ≤ er (c.eps R₀ j) := by
      refine (ze_finset _ _).trans ?_
      calc _ ≤ ∑ i, ‖(M.I 0 (θ.2.2 i) ω G : ℂ) * earlier θ.2 i ω G‖ₑ * er (c.eps R₀ j) := Finset.sum_le_sum fun i _ => by
            rw [ze_mul, ze_base]; exact mul_le_mul_left' (H i).2 _
        _ ≤ 1 * er (c.eps R₀ j) := by rw [← Finset.sum_mul]; exact mul_le_mul_right' (pick_le _ _ _) _
        _ = _ := one_mul _
    refine leg_mul.trans ((add_le_add (mul_le_mul' ((u.2 t ht' ω G).trans (weight_le hL.A0 (k.le a.1) _)) s1) (mul_le_mul' (u.1 t ht' ω G) s2)).trans (le_of_eq ?_))
    ring

include hM hc th st hok hCK hl h0 w0 p0 kc k h4 in
theorem dum_clock (a : {a // Elig (2^j) (F.lab a)}) (e : ℝ) :
    LabClock S c.κ (er (((re F B).lab a.1).book c.c₀ * Real.exp (corC c CK * R^3)) * (er (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3)) * δ) +
        er (((re F B).lab a.1).book c.c₀ * Λ * Real.exp (corC c CK * R^3)) * δ * er (c.eps R₀ j))
      (dumResJ W P f R (2^j) j c.c₀ e (f.lab a.1)) := by
  obtain ⟨hp,ht⟩ := FH.R6.CN.tr_ok hM hc th st (F.lab a.1).anchor (M.nT 0 R)
  set X := er (((re F B).lab a.1).book c.c₀ * Real.exp (corC c CK * R^3)) * (er (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3)) * δ) +
        er (((re F B).lab a.1).book c.c₀ * Λ * Real.exp (corC c CK * R^3)) * δ * er (c.eps R₀ j)
  refine ⟨⟨fun _ => X,measurable_const,?_,?_⟩⟩
  · change ∫⁻ θ, X ∂M.trLaw (F.lab a.1).anchor R (M.nT 0 R) ≤ X
    rw [lintegral_const, measure_univ, mul_one]
  · change ∀ᵐ q ∂M.trLaw (F.lab a.1).anchor R (M.nT 0 R), _
    refine ht.mono fun q hq t _ ω G => ?_
    change leg S (excludeJ (F.lab a.1) R G (-∑ i, trialJ W P (f.lab a.1) q i ω G * resJ W P f R (2^j) j (q.2 i) ω G)) ≤
      X * er (Real.exp (-((c.κ-1)*((M.kE ∅ : ℕ):ℝ))))
    rw [hM.balg.k0]
    simp only [Nat.cast_zero, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
    by_cases hG : M.has (M.B (F.lab a.1).anchor (4*R)) G
    · unfold excludeJ; rw [if_pos hG, leg_zero]; exact zero_le _
    · refine (leg_exclude _ _ _).trans ?_
      rw [leg_neg]
      have H := fun i => res_leg hM hc th st hok hCK hl h0 w0 p0 kc k h4 (hq i) ω G
      have T := tries_leg hM hc th st hok hCK hl h0 w0 p0 kc k a.2 hq ω G hG
      refine (leg_finset _ _).trans ((Finset.sum_le_sum fun i _ => leg_mul.trans
        (add_le_add (mul_le_mul_left' (H i).1 _) (mul_le_mul_left' (H i).2 _))).trans ?_)
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      exact add_le_add (mul_le_mul_right' T.2 _) (mul_le_mul_right' T.1 _)

#print axioms cluster_clock
#print axioms true_clock
#print axioms dum_clock
end FH.B86T

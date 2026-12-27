/-
FH.B86T_ClockStep. The step of (H14) for the whole state: potential, five kinds of labels, second book.
-/
import FH.B86T_ClockFam
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86T
open Classical FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B FH.B86D
open FH.C86Z (InnerJ PotJ LabelJ FamJ newPotJ chooseJ clusterJ failedJ trueResJ dumResJ newFamJ stepJ)
open FH.W13 (Jet Legal)
open FH.B86A (re next)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] {S : Finset α}
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ CK : ℝ}
  {j : ℕ} {U V : Pot M} {F : Fam M 0} {δ x y : ℝ≥0∞} {B : F.ι → ℝ} {Λ : ℝ}
  {W : InnerJ α M} {P : PotJ α U} {P' : PotJ α V} {f : FamJ α F}

theorem SiteLeg.add (h : SiteLeg P S x) (h' : SiteLeg P' S y) : SiteLeg (P.add P') S (x+y) := by
  intro ω G z
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have e := Finset.sum_disjSum T.toLeft T.toRight (fun a => if z ∈ (U.add V).sup a then leg S ((P.add P').val a ω G) else 0)
  rw [Finset.toLeft_disjSum_toRight] at e
  refine e.le.trans ?_
  exact add_le_add ((ENNReal.sum_le_tsum _).trans (h ω G z)) ((ENNReal.sum_le_tsum _).trans (h' ω G z))

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : StartS mG ok agree c R₀ j U F) (hok : OkC ok) (hCK : 0 ≤ CK)
  (hl : ∀ a, Legal ok (f.lab a)) (h0 : f.Proj 0) (w0 : W.Proj 0) (p0 : P.Proj 0)
  (kc : KerClock ok W S δ CK (c.Rj R₀ j)) (k : Clk S δ c R₀ j P f B Λ) (h4 : 69984 * c.Cv^2 ≤ c.C4)
  (h5 : 2 * (2 + c.CP * (3 + 2 * c.ϱ)) ≤ c.c₀ * R₀) (h6 : 5 ≤ R₀)
local notation "R" => c.Rj R₀ j

include hM hc th hCK k in
theorem grow : 1 ≤ R ∧ 1 ≤ Λ * Real.exp (growC c CK * R^3) ∧ Λ ≤ Λ * Real.exp (growC c CK * R^3) ∧
    Lam1 c R₀ CK j Λ ≤ Λ * Real.exp (growC c CK * R^3) ∧
    2 * (Λ * Real.exp ((corC c CK + resC c CK) * R^3)) ≤ Λ * Real.exp (growC c CK * R^3) ∧
    Λ * Real.exp (resC c CK * R^3) ≤ Λ * Real.exp (growC c CK * R^3) ∧
    Λ + 729*c.Cv*R^3 * Λ * Real.exp (corC c CK * R^3) ≤ Λ * Real.exp (growC c CK * R^3) := by
  have r1 := FH.R6.Rj1 hc th.h1 j
  have r3 : 1 ≤ R^3 := one_le_pow₀ r1
  obtain ⟨c1,c2,c3⟩ := corC_nn hc hCK
  have l1 := k.one
  have l0 : 0 ≤ Λ := by linarith
  have cv := hc.v
  have g : ∀ x : ℝ, x ≤ growC c CK → Λ * Real.exp (x*R^3) ≤ Λ * Real.exp (growC c CK * R^3) := fun x hx =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hx (by linarith))) l0
  have g0 : 0 ≤ growC c CK := by unfold growC; linarith
  have g1 : Λ ≤ Λ * Real.exp (growC c CK * R^3) := by simpa using g 0 g0
  refine ⟨r1,l1.trans g1,g1,g _ (by unfold growC; linarith),?_,g _ (by unfold growC; linarith),?_⟩
  · have : 2 * Real.exp ((corC c CK + resC c CK) * R^3) ≤ Real.exp (growC c CK * R^3) := by
      have e : growC c CK * R^3 = (corC c CK + resC c CK) * R^3 + (corC c CK + 729*c.Cv + 2)*R^3 := by unfold growC; ring
      rw [e, Real.exp_add, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have h := Real.add_one_le_exp ((corC c CK + 729*c.Cv + 2)*R^3)
      nlinarith
    nlinarith
  · have : 1 + 729*c.Cv*R^3 * Real.exp (corC c CK * R^3) ≤ Real.exp (growC c CK * R^3) := by
      have h := Real.add_one_le_exp (729*c.Cv*R^3)
      have h1 : 1 ≤ Real.exp (corC c CK * R^3) := Real.one_le_exp (by positivity)
      calc _ ≤ (729*c.Cv*R^3+1) * Real.exp (corC c CK * R^3) := by nlinarith
        _ ≤ Real.exp (729*c.Cv*R^3) * Real.exp (corC c CK * R^3) := mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
        _ = Real.exp ((729*c.Cv + corC c CK)*R^3) := by rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by unfold growC; linarith) (by linarith))
    calc _ = Λ * (1 + 729*c.Cv*R^3 * Real.exp (corC c CK * R^3)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this l0

include hM hc th st hok hCK hl h0 w0 p0 kc k h4 h5 h6 in
set_option maxHeartbeats 1600000 in
/-- **(H14)**: the clock state passes to the next stage with Λ exp(C R³); C does not read R₀. -/
theorem clk_step : Clk S δ c R₀ (j+1) (stepJ W P f R (2^j) j c.c₀ (c.eps R₀ j)).pot (stepJ W P f R (2^j) j c.c₀ (c.eps R₀ j)).fam
    (next F U B R (2^j) j c.c₀ (c.eps R₀ j)) (Λ * Real.exp (growC c CK * R^3)) := by
  obtain ⟨r1,g1,g2,g3,g4,g5,g6⟩ := grow hM hc th hCK k
  have hR : 0 ≤ R := by linarith
  have b0 := B0 hM hc th st k
  have l0 : 0 ≤ Λ := zero_le_one.trans k.one
  have e0 : 0 ≤ c.eps R₀ j := by
    have := hc.pos.2.2.2.2
    unfold Cst.eps; positivity
  set Λ' := Λ * Real.exp (growC c CK * R^3)
  have L0 : 0 ≤ Λ' := by linarith
  refine ⟨g1,FH.B86A.next_ge (fun a => (st.lab a).1.A0) k.le hR e0,FH.B86A.next_ble hM hc th hok st k.le k.ble h5 h6,?_,?_⟩
  · rintro (cl | a | ⟨i,a⟩)
    · refine (cluster_clock hM hc th st hok hCK hl h0 w0 p0 kc k cl).mono (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
      refine mul_le_mul_of_nonneg_left g3 (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => ?_)))
      have := FH.B86A.psize_le (U := U) (c₀ := c.c₀) (fun a => (st.lab a).1.A0) k.le hR (cl.1.2 i)
      exact this.1.trans this.2
    · exact (k.lab a.1).mono (mul_le_mul_right' (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left g2 (mul_nonneg (Nat.cast_nonneg _) (b0 a.1)))) _)
    · have hb := b0 a.1
      have m1 : (1:ℝ) ≤ (F.lab a.1).m := by exact_mod_cast (st.lab a.1).1.m1
      have p1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
      have mc : (((F.lab a.1).m + 2^j : ℕ) : ℝ) = (F.lab a.1).m + 2^j := by push_cast; rfl
      have k0 := bk_nn (B := B) hM hc th st b0 a.1
      match i with
      | 0 =>
        change LabClock S c.κ (er ((((F.lab a.1).m + 2^j : ℕ):ℝ) * B a.1 * Λ') * δ) (chooseJ ((0:Fin 3) = 0) (failedJ R (2^j) (f.lab a.1))
          (chooseJ ((0:Fin 3) = 1) (trueResJ W P f R (2^j) j (c.eps R₀ j) (f.lab a.1)) (dumResJ W P f R (2^j) j c.c₀ (c.eps R₀ j) (f.lab a.1))))
        refine LabClock.choose (fun _ => ?_) (fun h => absurd rfl h)
        refine (failed_clock (st.lab a.1).1 (k.lab a.1) _ _).mono (mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _)
        rw [mc]
        have : 0 ≤ B a.1 * Λ' := by positivity
        have h2 : B a.1 * Λ ≤ B a.1 * Λ' := mul_le_mul_of_nonneg_left g2 hb
        nlinarith
      | 1 =>
        change LabClock S c.κ (er ((((F.lab a.1).m + 2^j : ℕ):ℝ) * (B a.1 * c.eps R₀ j) * Λ') * δ) (chooseJ ((1:Fin 3) = 0) (failedJ R (2^j) (f.lab a.1))
          (chooseJ ((1:Fin 3) = 1) (trueResJ W P f R (2^j) j (c.eps R₀ j) (f.lab a.1)) (dumResJ W P f R (2^j) j c.c₀ (c.eps R₀ j) (f.lab a.1))))
        refine LabClock.choose (fun h => absurd h (by decide)) (fun _ => LabClock.choose (fun _ => ?_) (fun h => absurd rfl h))
        refine (true_clock hM hc th st hok hCK hl h0 w0 p0 kc k h4 a).mono ?_
        have e1 : er ((F.lab a.1).m * B a.1 * Λ) * δ * er (c.eps R₀ j) + er (B a.1) * (er (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3)) * δ) =
            er ((F.lab a.1).m * B a.1 * Λ * c.eps R₀ j + B a.1 * (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3))) * δ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ (F.lab a.1).m * B a.1 * Λ), ENNReal.ofReal_mul hb]
          ring
        rw [e1]
        refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
        rw [mc]
        have q0 : 0 ≤ B a.1 * c.eps R₀ j := by positivity
        have q1 := mul_le_mul_of_nonneg_left g2 (mul_nonneg (Nat.cast_nonneg (F.lab a.1).m) q0)
        have q2 := mul_le_mul_of_nonneg_left g5 q0
        have q3 : B a.1 * c.eps R₀ j * Λ' ≤ 2^j * (B a.1 * c.eps R₀ j * Λ') := le_mul_of_one_le_left (by positivity) p1
        nlinarith
      | 2 =>
        change LabClock S c.κ (er ((((F.lab a.1).m + 2^j : ℕ):ℝ) * (6*R^6*((re F B).lab a.1).book c.c₀ * c.eps R₀ j) * Λ') * δ) (chooseJ ((2:Fin 3) = 0) (failedJ R (2^j) (f.lab a.1))
          (chooseJ ((2:Fin 3) = 1) (trueResJ W P f R (2^j) j (c.eps R₀ j) (f.lab a.1)) (dumResJ W P f R (2^j) j c.c₀ (c.eps R₀ j) (f.lab a.1))))
        refine LabClock.choose (fun h => absurd h (by decide)) (fun _ => LabClock.choose (fun h => absurd h (by decide)) (fun _ => ?_))
        refine (dum_clock hM hc th st hok hCK hl h0 w0 p0 kc k h4 a _).mono ?_
        set bk := ((re F B).lab a.1).book c.c₀
        have e1 : er (bk * Real.exp (corC c CK * R^3)) * (er (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3)) * δ) +
            er (bk * Λ * Real.exp (corC c CK * R^3)) * δ * er (c.eps R₀ j) =
            er (bk * Real.exp (corC c CK * R^3) * (c.eps R₀ j * Λ * Real.exp (resC c CK * R^3)) + bk * Λ * Real.exp (corC c CK * R^3) * c.eps R₀ j) * δ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ bk * Real.exp (corC c CK * R^3)),
            ENNReal.ofReal_mul (by positivity : 0 ≤ bk * Λ * Real.exp (corC c CK * R^3))]
          ring
        rw [e1]
        refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal ?_) _
        rw [mc]
        have q0 : 0 ≤ bk * c.eps R₀ j := by positivity
        have E1 : Real.exp ((corC c CK + resC c CK) * R^3) = Real.exp (corC c CK * R^3) * Real.exp (resC c CK * R^3) := by
          rw [← Real.exp_add]; congr 1; ring
        have r3 : 0 ≤ R^3 := by positivity
        have x2 : 1 ≤ Real.exp (resC c CK * R^3) := Real.one_le_exp (mul_nonneg (corC_nn hc hCK).2.1 r3)
        have q2 := mul_le_mul_of_nonneg_left g4 q0
        have r6 : 1 ≤ R^6 := one_le_pow₀ r1
        have q3 : bk * Λ * Real.exp (corC c CK * R^3) * c.eps R₀ j ≤ bk * c.eps R₀ j * (Λ * Real.exp ((corC c CK + resC c CK) * R^3)) := by
          rw [E1]
          have : 0 ≤ bk * c.eps R₀ j * (Λ * Real.exp (corC c CK * R^3)) := by positivity
          nlinarith
        have q4 : bk * c.eps R₀ j * Λ' ≤ (((F.lab a.1).m:ℝ) + 2^j) * (6*R^6*bk * c.eps R₀ j) * Λ' := by
          have : 1 ≤ (((F.lab a.1).m:ℝ) + 2^j) * (6*R^6) := by nlinarith
          have w : 0 ≤ bk * c.eps R₀ j * Λ' := by positivity
          nlinarith
        refine le_trans ?_ q4
        refine le_trans ?_ q2
        rw [E1] at q3 ⊢
        nlinarith
  · refine fun ω G z => ((k.site.add (new_siteLeg hM hc th st hok hCK hl h0 w0 p0 kc k)) ω G z).trans ?_
    rw [← add_mul, ← ENNReal.ofReal_add l0 (by unfold nearB; have := hc.v; positivity)]
    refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (le_trans ?_ g6)) _
    have : nearB c R₀ j ≤ 729*c.Cv*R^3 := by
      unfold nearB
      have := hc.v
      refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
      have := FH.R6.CN.lam0 hc th.h1 j
      have : 0 ≤ c.lam R₀ j * 2^j := by positivity
      linarith
    gcongr

#print axioms clk_step
end FH.B86T

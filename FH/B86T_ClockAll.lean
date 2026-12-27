/-
FH.B86T_ClockAll. (H14) through all stages, and (H12) at one cell of the potential of stage N, for every history.
-/
import FH.B86T_ClockStep
import FH.B86T_Family
open MeasureTheory
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.B86T
open Classical FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B FH.B86D
open FH.C86Z (InnerJ PotJ LabelJ FamJ stageJ correctionJ)
open FH.W13 (Jet Legal)
open FH.B86A (re next liftA)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] {S : Finset α}
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ CK : ℝ}
  {F : Fam M 0} {δ : ℝ≥0∞} {B : F.ι → ℝ} {Λ : ℝ} {N : ℕ}
  {W : InnerJ α M} {H : FamJ α F}

/-- growth before stage j -/
def grown (c : Cst) (R₀ CK Λ : ℝ) (j : ℕ) : ℝ := Λ * Real.exp (∑ i ∈ Finset.range j, growC c CK * c.Rj R₀ i ^ 3)

variable (hM : Mod6 M mG Ki ok 0 agree c C₅ R₀) (hc : c.Ok) (th : ThU c C₅ R₀)
  (st : ∀ j < N, StartS mG ok agree c R₀ j (stage c R₀ F j).1 (stage c R₀ F j).2) (hok : OkC ok) (hCK : 0 ≤ CK)
  (hl : ∀ a, Legal ok (H.lab a)) (h0 : H.Proj 0) (w0 : W.Proj 0)
  (kc : ∀ j < N, KerClock ok W S δ CK (c.Rj R₀ j)) (h4 : 69984 * c.Cv^2 ≤ c.C4)
  (h5 : 2 * (2 + c.CP * (3 + 2 * c.ϱ)) ≤ c.c₀ * R₀) (h6 : 5 ≤ R₀)
  (k0 : Clk S δ c R₀ 0 (stageJ W c R₀ H 0).pot (stageJ W c R₀ H 0).fam B Λ)

include hM hc th st hok hl in
theorem legal_all : ∀ j ≤ N, ∀ a, Legal ok ((stageJ W c R₀ H j).fam.lab a)
  | 0, _ => hl
  | j+1, hj => FH.W13.fam_legal hM hc th (st j hj) hok (legal_all j (Nat.le_of_succ_le hj)) _ _

include hM hc th st hok hCK hl h0 w0 kc h4 h5 h6 k0 in
/-- **(H14)** -/
theorem clk_all : ∀ j ≤ N, ∃ B', Clk S δ c R₀ j (stageJ W c R₀ H j).pot (stageJ W c R₀ H j).fam B' (grown c R₀ CK Λ j)
  | 0, _ => ⟨B, by unfold grown; simpa using k0⟩
  | j+1, hj => by
    obtain ⟨B',k⟩ := clk_all j (Nat.le_of_succ_le hj)
    obtain ⟨p0,f0⟩ := FH.C86Z.proj_stage w0 h0 c R₀ j
    have := clk_step hM hc th (st j hj) hok hCK (legal_all (W := W) hM hc th st hok hl j (Nat.le_of_succ_le hj)) f0 w0 p0 (kc j hj) k h4 h5 h6
    refine ⟨next (stage c R₀ F j).2 (stage c R₀ F j).1 B' (c.Rj R₀ j) (2^j) j c.c₀ (c.eps R₀ j),?_⟩
    have e : grown c R₀ CK Λ (j+1) = grown c R₀ CK Λ j * Real.exp (growC c CK * c.Rj R₀ j ^ 3) := by
      unfold grown; rw [Finset.sum_range_succ, Real.exp_add]; ring
    rw [e]
    exact this

/-- the exponent of (H12), before R₀ -/
def expB (c : Cst) (CK Λ : ℝ) : ℝ := 2 * max (Real.log Λ) (growC c CK)

include hc hCK in
theorem grown_le (h1 : 1 ≤ R₀) (hΛ : 1 ≤ Λ) (j : ℕ) :
    0 ≤ expB c CK Λ ∧ grown c R₀ CK Λ j * Real.exp (corC c CK * c.Rj R₀ j ^ 3) ≤ Real.exp (expB c CK Λ * c.Rj R₀ j ^ (3:ℝ)) := by
  have cv := hc.v
  obtain ⟨c1,c2,c3⟩ := corC_nn hc hCK
  have gc : corC c CK ≤ growC c CK := by unfold growC; linarith
  have m0 : 0 ≤ max (Real.log Λ) (growC c CK) := (Real.log_nonneg hΛ).trans (le_max_left _ _)
  have r1 := FH.R6.Rj1 hc h1 j
  refine ⟨by unfold expB; positivity,?_⟩
  have h := recur (r := c.ϱ) (R := R₀) (C := max (Real.log Λ) (growC c CK)) (by linarith [hc.r.1]) h1 m0
    (fun j => Real.log Λ + ∑ i ∈ Finset.range j, growC c CK * c.Rj R₀ i ^ 3) (by simp) j (fun i _ => by
      simp only [Finset.sum_range_succ]
      have : 0 ≤ (R₀*c.ϱ^i)^3 := by
        have := FH.R6.Rj1 hc h1 i
        have h : 0 ≤ c.Rj R₀ i := by linarith
        exact pow_nonneg h 3
      have h2 : growC c CK * c.Rj R₀ i ^ 3 ≤ max (Real.log Λ) (growC c CK) * (R₀*c.ϱ^i)^3 := mul_le_mul_of_nonneg_right (le_max_right _ _) this
      linarith)
  have e : grown c R₀ CK Λ j = Real.exp (Real.log Λ + ∑ i ∈ Finset.range j, growC c CK * c.Rj R₀ i ^ 3) := by
    rw [Real.exp_add, Real.exp_log (by linarith)]; rfl
  rw [e, ← Real.exp_add]
  refine Real.exp_le_exp.2 (le_trans ?_ h)
  have h3 : corC c CK * c.Rj R₀ j ^ 3 ≤ max (Real.log Λ) (growC c CK) * (R₀*c.ϱ^j)^3 :=
    mul_le_mul_of_nonneg_right (gc.trans (le_max_right _ _)) (by positivity : 0 ≤ c.Rj R₀ j ^ 3)
  exact add_le_add_left h3 _

variable {h : ℕ → ℝ} (Bk : Books c R₀ F h N)
  (hm : ∀ j < N, ∀ (a : {a // Elig (2^j) ((stage c R₀ F j).2.lab a)}) ω G,
    (correctionJ W (stageJ W c R₀ H j).pot ((stageJ W c R₀ H j).fam.lab a.1) (c.Rj R₀ j) ω G).mass ≤
      c.Rj R₀ j ^ 67 * (liftA (h j) ((stage c R₀ F j).2.lab a.1)).book c.c₀)

include hM hc th st hok hCK hl h0 w0 kc h4 h5 h6 k0 Bk hm in
set_option maxHeartbeats 1000000 in
/-- **(H12) at one cell**, for every history and every marker set -/
theorem h12 (hN : 0 < N) {t : ℝ} (ht : 0 ≤ t) (hδ : δ = er t) (k : ℕ) (hL : Large (jetC c.Cv k) (67+9+k) c.ν R₀)
    (hL' : Large (budget c.ϱ * (729*c.Cv)) 3 3 R₀) (ω : M.Hist) (G : ML M) (z : M.Cell) :
    leg S ((stageJ W c R₀ H N).pot.on {z} ω G) ≤
      er (FH.HR.varpi (clockC c.ϱ (expB c CK Λ)) (1/2) c.ν (FH.HR.dlt (jetC c.Cv k) 67 c.ν c.ϱ R₀ 0 k) R₀ t) := by
  have cv := hc.v
  have rh : 1 < c.ϱ := by linarith [hc.r.1]
  have hp : 0 ≤ jetC c.Cv k := by unfold jetC; positivity
  let Q := Labels fun j => (stage c R₀ F j).2
  let g : Q → ℝ≥0∞ := fun q => leg S (correctionJ W (stageJ W c R₀ H q.1).pot ((stageJ W c R₀ H q.1).fam.lab q.2.1) (c.Rj R₀ q.1) ω G)
  have gt : ∀ q : Q, g q ≠ ⊤ := fun q => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (leg_sub_mass S _)
  refine (leg_sumJ _).trans ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have e1 : ∀ a, leg S ((stageJ W c R₀ H N).pot.read {z} ω G a) = if z ∈ (stage c R₀ F N).1.sup a then g (src c R₀ F N a) else 0 := by
    intro a
    unfold PotJ.read
    by_cases hz : z ∈ (stage c R₀ F N).1.sup a
    · rw [if_neg (by rw [Finset.disjoint_singleton_right]; exact fun h => h hz), if_pos hz, src_val]
    · rw [if_pos (Finset.disjoint_singleton_right.2 hz), if_neg hz, leg_zero]
  simp only [e1]
  rw [← Finset.sum_filter]
  set T1 := T.filter fun a => z ∈ (stage c R₀ F N).1.sup a
  let TQ : Finset Q := T1.map ⟨src c R₀ F N,src_inj N⟩
  have hTQ : ∀ q ∈ TQ, q.1 < N ∧ z ∈ supp c R₀ q.2 := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_map.1 hq
    refine ⟨src_lt a,?_⟩
    have := (Finset.mem_filter.1 ha).2
    rw [src_sup] at this; exact this
  have e2 : ∑ a ∈ T1, g (src c R₀ F N a) = er (∑ q ∈ TQ, (g q).toReal) := by
    rw [Finset.sum_map, ENNReal.ofReal_sum_of_nonneg fun _ _ => ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun a _ => (ENNReal.ofReal_toReal (gt _)).symm
  rw [e2]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [splitSum]
  have b0 := (grown_le (R₀ := R₀) (CK := CK) hc hCK th.h1 k0.one 0).1
  refine clock rh hc.n.1 hp b0 hL' hL ht _ _ ?_ ?_
  · intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 hj
    have hjN := (hTQ q hq).1
    set j := q.1
    obtain ⟨B',K⟩ := clk_all hM hc th st hok hCK hl h0 w0 kc h4 h5 h6 k0 j hjN.le
    obtain ⟨p0,f0⟩ := FH.C86Z.proj_stage w0 h0 c R₀ j
    have r1 := FH.R6.Rj1 hc th.h1 j
    have G1 := (grown_le (R₀ := R₀) (CK := CK) hc hCK th.h1 k0.one j).2
    have b1 := bk_nn hM hc th (st j hjN) (B0 hM hc th (st j hjN) K)
    let X := Real.exp (expB c CK Λ * c.Rj R₀ j ^ (3:ℝ))
    calc ∑ a ∈ fiber TQ j, (g ⟨j,a⟩).toReal ≤ ∑ a ∈ fiber TQ j, ((re (stage c R₀ F j).2 B').lab a.1).book c.c₀ * (X * t) := by
          refine Finset.sum_le_sum fun a _ => ?_
          refine ENNReal.toReal_le_of_le_ofReal (by have := b1 a.1; positivity) ?_
          refine (cor_leg hM hc th (st j hjN) hok hCK (legal_all (W := W) hM hc th st hok hl j hjN.le) f0 w0 p0 (kc j hjN) K a.2 ω G).trans ?_
          rw [hδ, ← ENNReal.ofReal_mul (by have := b1 a.1; have := K.one; positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc (Label.book _ _), mul_assoc (Label.book _ _)]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right G1 ht) (b1 a.1)
      _ = (∑ a ∈ fiber TQ j, ((re (stage c R₀ F j).2 B').lab a.1).book c.c₀) * (X * t) := by rw [Finset.sum_mul]
      _ ≤ (729*c.Cv*c.Rj R₀ j ^ 3) * (X * t) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine (near_book hM hc th (st j hjN) hok K z (fiber TQ j) fun a ha => (hTQ ⟨j,a⟩ (Finset.mem_preimage.1 ha)).2).trans ?_
          unfold nearB
          refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 ?_)
          have := FH.R6.CN.lam0 hc th.h1 j
          have : 0 ≤ c.lam R₀ j * 2^j := by positivity
          linarith
      _ = t * (729*c.Cv*c.Rj R₀ j ^ (3:ℝ)) * X := by
          rw [show c.Rj R₀ j ^ (3:ℝ) = c.Rj R₀ j ^ 3 by norm_cast]; ring
  · intro j hj
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.1 hj
    have hjN := (hTQ q hq).1
    set j := q.1
    rw [term, if_pos (Nat.zero_le _)]
    refine le_trans ?_ (jet (F := up c R₀ F h j) (D := 67) (Bk j hjN) (z := z) (T := fiber TQ j)
      (fun b h' => (hTQ ⟨j,b⟩ (Finset.mem_preimage.mp h')).2) k (fun b => (g ⟨j,b⟩).toReal) (fun b h' => ?_))
    · refine Finset.sum_le_sum fun a _ => ?_
      have hd0 := diam_nonneg (supp c R₀ (F := up c R₀ F h j) a)
      exact le_mul_of_one_le_left ENNReal.toReal_nonneg (one_le_pow₀ (by linarith))
    · have h1 := hm j hjN b ω G
      have h2 : (g ⟨j,b⟩).toReal ≤ _ := ENNReal.toReal_le_of_le_ofReal (FH.W13.Jet.mass_nn _) (leg_sub_mass S _)
      refine h2.trans (h1.trans (le_of_eq ?_))
      congr 1
      exact (Real.rpow_natCast _ 67).symm

#print axioms clk_all
#print axioms h12
end FH.B86T

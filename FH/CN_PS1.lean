/-
FH.CN_PS1: copy of the THEOREMS of FH.PF_S1 for the corrected local condition `LCrS` (class `StartS`, FH.CN_Sep); the definitions are those of FH.PF_S1. No axioms, no `sorry`.
-/
import FH.PF_S1
import FH.CN_PSng
import FH.CN_PSn3
import FH.CN_PS3
import FH.CN_C10
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF.CN
open FH.C FH.PB FH.R5  FH.BR Classical
open FH.R6 hiding B1 C14 C40 C_10_6 Cv48 D0pos D0top D_hol D_ratio Dl Dl0 Dwt E0_le E0m E19 E19_le E19_le' E19_pos El GA_hol GA_le GA_marks GA_meas GA_meas0 GA_reads GA_real GAi_hol GAi_le GAi_meas GAi_reads GAi_real GAsum_meas I_reads KKtop Km NDle NI_le N_hol N_inner N_le Pre5 R50 S32 S_in4 V17 Vok Von al al0 book0 c19 c20 cV cV_ok card_le cells_in clus_ok clus_val conn32 conn_union dp dp0 dp_inr dum_ok e13 el_near elig_near eps0 expo fail_ok fail_reads gPow_ok' gp half hol_prod intK kE_union lam0 lamW lam_eq lam_succ lam_tail lam_up log2 mr4 mr5 near_sum new_B new_lab new_ok nums ofR_mul ofR_mul3 on_le part_ok plainQ pre6 res_hol res_le res_meas res_reads res_real s1Q side3 single_le sup_in tS_card tS_ne thr tr_ok tru_ok tt0 u_le un_meas wt wt_norm wum ze ze0
open FH.R6.CN
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
  {j : ℕ} {U : Pot M} {F : Fam M g}
  (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) (hk : OkC ok) (st : StartS mG ok agree c R₀ j U F) (ev : Ev M mG g)
  {y : Fld} (hy : ‖y‖ ≤ c.del R₀ (j + 1))
local notation "RR" => c.Rj R₀ j
local notation "VV" => Vpot U F (c.Rj R₀ j) (2 ^ j) j
section ph
variable (U : Pot M) (F : Fam M g) (R : ℝ) (W : ℕ) (c₀ : ℝ) (E : M.Hist → ML M → ℂ) (y : Fld)
variable {U F R W c₀ E y}
theorem ph_inv (hs : ∀ p, SigmaFinite (aL U F R W c₀ p).π) {I I' : Type} [Fintype I] [Fintype I'] (σ : I ≃ I') (p : I' → F.ι ⊕ {a : F.ι // Elig W (F.lab a)}) : ph U F R W c₀ E y (p ∘ σ) = ph U F R W c₀ E y p := by
  unfold ph
  have e : Cm (p ∘ σ) ↔ Cm p := ⟨fun h i l hil a b => by
      have := h (σ.symm i) (σ.symm l) (fun h => hil (σ.symm.injective h)); simp only [Function.comp, Equiv.apply_symm_apply] at this; exact this a b,
    fun h i l hil a b => h (σ i) (σ l) (fun h => hil (σ.injective h)) a b⟩
  by_cases h : Cm p
  · rw [if_pos h, if_pos (e.2 h)]; exact Te_re σ (fun i => aL U F R W c₀ (p i)) fun i => hs _
  · rw [if_neg h, if_neg fun h' => h (e.1 h')]
end ph
variable {K : ℝ≥0} (hE : EO mG g (dn U (Vpot U F (c.Rj R₀ j) (2 ^ j) j) y) K)
include hM hc th hk st hy in
theorem aL_LS : LS mG agree y (aL U F RR (2 ^ j) c.c₀) := ⟨fun p => p_lo hM hc th hk st hy p, sP hM hc th st⟩
include hM hc th hk st hy ev hE in
theorem ph_fin : ∑' x : Ls (F.ι ⊕ {a : F.ι // Elig (2 ^ j) (F.lab a)}), (wf x.1 : ℝ≥0∞) * ‖ph U F RR (2 ^ j) c.c₀ (dn U VV y) y x.2‖ₑ ≠ ⊤ := by
  have hL := aL_LS hM hc th hk st hy
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := K)) (ls_fin hL.sA)) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [mul_left_comm]; refine mul_le_mul_left' ?_ _
  unfold ph; split_ifs
  · exact Te_en ev hE fun i => hL.lo _
  · simp
include hM hc th hk st hy in
/-- the values of `V` are summable, uniformly -/
theorem GA_sm : ∃ d : {a : F.ι // Elig (2 ^ j) (F.lab a)} → ℝ≥0, Summable d ∧ ∀ b ω G, ‖-GA U (F.lab b.1) RR y ω G‖ ≤ d b := by
  have d0 : ∀ b : {a : F.ι // Elig (2 ^ j) (F.lab a)}, 0 ≤ dA RR c.c₀ (F.lab b.1) := fun b => mul_nonneg (by have := Rj0 hc th.h1 j; positivity) (book0 (st.lab b.1).1.A0 _)
  refine ⟨fun b => ⟨_, d0 b⟩, ?_, fun b ω G => by rw [norm_neg]; exact GA_le hM hc th hk st (El.of hM hc th st b.1 b.2) hy⟩
  have h := sE hM hc th st (6 * RR ^ 6) (by have := Rj0 hc th.h1 j; positivity) fun a => Elig (2 ^ j) (F.lab a)
  rw [← ENNReal.tsum_coe_ne_top_iff_summable]
  refine ne_top_of_le_ne_top h (ENNReal.tsum_le_tsum fun a => ?_)
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (dA_le hM hc th st a.1)
include hM hc th hk st hy in
theorem dn_exp (ω : M.Hist) (G : ML M) : M.w y ω * Complex.exp (U.tot y ω G) = dn U VV y ω G * Complex.exp (∑' b : {a : F.ι // Elig (2 ^ j) (F.lab a)}, -GA U (F.lab b.1) RR y ω G) := by
  unfold dn
  rw [tsum_neg, Complex.exp_neg]
  have : (VV).tot y ω G = ∑' b : {a : F.ι // Elig (2 ^ j) (F.lab a)}, GA U (F.lab b.1) RR y ω G := rfl
  rw [this, mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), mul_one]
include hM hc th hk st hy ev hE in
/-- one list of true labels, all lists of dummies -/
theorem st1a (A : Ls F.ι) : zt F.lab (fun a => (F.lab a).S) (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) y A.2 =
    ∑' x : Ls {a : F.ι // Elig (2 ^ j) (F.lab a)}, ((wf x.1 : ℝ) : ℂ) * ph U F RR (2 ^ j) c.c₀ (dn U VV y) y (mrg (A, x)) := by
  have hL := aL_LS (U := U) hM hc th hk st hy
  have cm : ∀ x : Ls {a : F.ι // Elig (2 ^ j) (F.lab a)}, Cm (mrg (A, x)) ↔ Pairwise fun i l => Disjoint (F.lab (A.2 i)).S (F.lab (A.2 l)).S := fun x =>
    ⟨fun h i l hil => h (.inl i) (.inl l) (fun h => hil (Sum.inl.inj h)) rfl rfl, fun h i l hil a b => by
      rcases i with i | i <;> rcases l with l | l
      · exact h fun h => hil (congrArg _ h)
      · exact absurd b Bool.false_ne_true
      · exact absurd a Bool.false_ne_true
      · exact absurd a Bool.false_ne_true⟩
  unfold zt
  by_cases h : Pairwise fun i l => Disjoint (F.lab (A.2 i)).S (F.lab (A.2 l)).S
  · rw [if_pos h]
    obtain ⟨d, sd, hd⟩ := GA_sm (U := U) hM hc th hk st hy
    simp only [dn_exp hM hc th hk st hy]
    have T := Te_exp (L := fun i => F.lab (A.2 i)) ev hE (fun i => hL.lo (.inl (A.2 i))) (v := fun (b : {a : F.ι // Elig (2 ^ j) (F.lab a)}) ω G => -GA U (F.lab b.1) RR y ω G) (d := d) (fun b => (GA_meas hM hc th st (El.of hM hc th st b.1 b.2) y).neg) hd sd
    rw [T]
    refine tsum_congr fun x => ?_
    congr 1
    unfold ph; rw [if_pos ((cm x).2 h)]
    have D := Te_dum (E := dn U VV y) (y := y) (fun i => F.lab (A.2 i)) (fun l => aL U F RR (2 ^ j) c.c₀ (.inr (x.2 l))) (fun i => (hL.lo (.inl (A.2 i))).prob) (fun l => (hL.lo (.inr (x.2 l))).prob) (fun _ _ => rfl)
    have e : (fun i => aL U F RR (2 ^ j) c.c₀ (mrg (A, x) i)) = Sum.elim (fun i => F.lab (A.2 i)) fun l => aL U F RR (2 ^ j) c.c₀ (.inr (x.2 l)) := funext fun i => by cases i <;> rfl
    rw [e, D]; rfl
  · rw [if_neg h]
    refine ((tsum_congr fun x => ?_).trans tsum_zero).symm
    unfold ph; rw [if_neg fun h' => h ((cm x).1 h'), mul_zero]
end FH.PF.CN
#print axioms FH.PF.CN.st1a

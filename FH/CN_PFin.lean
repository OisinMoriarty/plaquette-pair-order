/-
FH.CN_PFin: copy of the THEOREMS of FH.PF_Fin for the corrected local condition `LCrS` (class `StartS`, FH.CN_Sep); the definitions are those of FH.PF_Fin. No axioms, no `sorry`.
-/
import FH.PF_Fin
import FH.CN_PSng
import FH.CN_PSn3
import FH.CN_PS3
import FH.CN_PS1
import FH.CN_PS2
import FH.CN_PC5
import FH.CN_C10
open MeasureTheory FH.C FH.PA FH.PB  FH.HI
open FH.R6 hiding B1 C14 C40 C_10_6 Cv48 D0pos D0top D_hol D_ratio Dl Dl0 Dwt E0_le E0m E19 E19_le E19_le' E19_pos El GA_hol GA_le GA_marks GA_meas GA_meas0 GA_reads GA_real GAi_hol GAi_le GAi_meas GAi_reads GAi_real GAsum_meas I_reads KKtop Km NDle NI_le N_hol N_inner N_le Pre5 R50 S32 S_in4 V17 Vok Von al al0 book0 c19 c20 cV cV_ok card_le cells_in clus_ok clus_val conn32 conn_union dp dp0 dp_inr dum_ok e13 el_near elig_near eps0 expo fail_ok fail_reads gPow_ok' gp half hol_prod intK kE_union lam0 lamW lam_eq lam_succ lam_tail lam_up log2 mr4 mr5 near_sum new_B new_lab new_ok nums ofR_mul ofR_mul3 on_le part_ok plainQ pre6 res_hol res_le res_meas res_reads res_real s1Q side3 single_le sup_in tS_card tS_ne thr tr_ok tru_ok tt0 u_le un_meas wt wt_norm wum ze ze0
open FH.R6.CN
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.PF.CN
section gen
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}
theorem F_LS' (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (st : StartS mG ok agree c R₀ j U F) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) : LS mG agree y F.lab :=
  ⟨fun a => LO.of5 (by linarith [hc.k, le_max_right c.Ccl 0]) (st.lab a).1 hy, sF hM hc th st⟩
/-- absolute convergence at the start of a stage -/
theorem abs_st (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (th : Th c C₅ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (st : StartS mG ok agree c R₀ j U F) (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG g agree c.ys) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) : AbsC U F y := by
  obtain ⟨K, h⟩ := md.eo (hy.trans (dl0 hc th.h1 j))
  exact absC md.ev (EO.exp md.ev h (tot_meas hM st.pot hN y) fun ω G => tot_bd hc th.h1 th.h2 st.c17 st.pot hN hy ω G) (F_LS' hM hc th st hy)
end gen
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- **every stage represents the exact trace** -/
theorem trace_all {D : Local} (hD : D.Good) (b : SBas D) {ε : ℝ} (hε : 0 < ε) (P : Params) (hP : P.τ = D.τ) (hor : Bool) (hev : Even d) (hd : 4 ≤ d) {c : Cst} {C₅ R₀ : ℝ} (hc : c.Ok) (th : Th c C₅ R₀) (h4 : 69984 * c.Cv ^ 2 ≤ c.C4)
    {ok : Finset (RC d J) → Finset (MkB d J) → Prop} {g : ℝ} (hM : Mod6 (pmC d J P hor) (mGB d J) KiB ok g agB c C₅ R₀) (hk : OkC (M := pmC d J P hor) ok) (i : ℕ) (hper : 200 * c.Rj R₀ i ≤ (pmC d J P hor).per)
    (hl : ∀ k ≤ i, LCrS (pmC d J P hor) ok g (c.Rj R₀ k) (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 c.r₀ c.K c.Ccl c.ccl c.Clow)
    (pr : ∀ k ≤ i, Pre5 (mGB d J) ok agB c R₀ k (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).2)
    {k : ℕ} (hki : k ≤ i + 1) {y : FHG.Fld} (hy : y.hor = hor) (hyk : ‖FH.W.cx y‖ ≤ c.del R₀ k) :
    Zrep (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).2 (FH.W.cx y) = ((FH.P.ZexP D ε P.μ P.ν d J y g : ℝ) : ℂ) := by
  have md := md5C (d := d) (J := J) (hP ▸ hD.τpos.le) hor hM.rate.1 hM.rate.2 hc.s.2.2
  rw [C_5_all hM hc th hk h4 md _ i hper hl pr k hki _ hyk]
  refine FH.PE.exact_allC b ε P hor d J hD hε hev hd hP hM.rate.1 hy ?_
  have h : ‖FH.W.cx y 3‖ ≤ 1 / 8 := (norm_le_pi_norm _ 3).trans (hyk.trans ((dl0 hc th.h1 k).trans hc.s.2.2))
  have e : FH.W.cx y 3 = ((y.s : ℝ) : ℂ) := rfl
  rw [e, Complex.norm_real, Real.norm_eq_abs] at h
  linarith
end FH.PF.CN
#print axioms FH.PF.CN.abs_st
#print axioms FH.PF.CN.trace_all

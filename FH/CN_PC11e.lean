/-
FH.CN_PC11e: copy of the THEOREMS of FH.PF_C11e for the corrected local condition `LCrS` (class `StartS`, FH.CN_Sep); the definitions are those of FH.PF_C11e. No axioms, no `sorry`.
-/
import FH.PF_C11e
import FH.CN_PSng
import FH.CN_PSn3
import FH.CN_PS3
import FH.CN_PS1
import FH.CN_PS2
import FH.CN_PC5
import FH.CN_PFin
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
/-- finite sum of the coefficients, from `B ≤ 1` and (C10) only -/
theorem sF' (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (h1 : 1 ≤ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (p : Pre5 mG ok agree c R₀ j U F) : ∑' a, ENNReal.ofReal (F.lab a).A ≠ ⊤ := by
  have r1 := Rj1 hc h1 j
  have cc := hc.pos.2.2.1
  set Φ := Fintype.card M.Cell * c.Rj R₀ j ^ (3 / 2 : ℝ)
  have fb : ∀ a, (F.lab a).fsum ≤ Φ := fun a => by
    obtain ⟨o, -, -, -, -, hr⟩ := p.lab a
    have ne : ∀ i, (M.B ((F.lab a).x i) (16 * (F.lab a).r i)).Nonempty := fun i => (hM.bconn _ _ (by linarith [(hr i).1])).1
    choose z hz using ne
    have iz : Function.Injective z := fun i k h => by
      by_contra hne
      exact Finset.disjoint_left.1 (o.dis i k hne) (hz i) (h ▸ hz k)
    have cd := Fintype.card_le_of_injective z iz
    unfold Label.fsum
    calc _ ≤ ∑ i : (F.lab a).nF, c.Rj R₀ j ^ (3 / 2 : ℝ) := Finset.sum_le_sum fun i _ => by
          have h2 := hc.r.2.2.1
          exact Real.rpow_le_rpow (by linarith [(hr i).1]) ((hr i).2.trans (div_le_self (by linarith) (by linarith))) (by norm_num)
      _ = Fintype.card (F.lab a).nF * c.Rj R₀ j ^ (3 / 2 : ℝ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast cd) (Real.rpow_nonneg (by linarith) _)
  have A0 := fun a => (p.lab a).1.A0
  have b := bk_sum (lam0 hc h1 j) p.B (m₀ := 0) (fun a => Nat.cast_nonneg _) A0 fun a => (p.lab a).1.conn.1
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top b) (ENNReal.ofReal_ne_top (r := Real.exp (c.c₀ * Φ)))) ?_
  rw [← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun a => ?_
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ENNReal.ofReal_mul' (Real.exp_pos _).le).le
  unfold Label.book
  rw [mul_assoc, ← Real.exp_add]
  exact le_mul_of_one_le_right (A0 a) (Real.one_le_exp (by have := mul_le_mul_of_nonneg_left (fb a) hc.c0.1.le; linarith))
theorem abs_pre (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (p : Pre5 mG ok agree c R₀ j U F) (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG g agree c.ys) {y : Fld} (hy : ‖y‖ ≤ c.del R₀ j) :
    (∃ K, EO mG g (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) K) ∧ LS mG agree y F.lab := by
  obtain ⟨K, h⟩ := md.eo (hy.trans (dl0 hc h1 j))
  exact ⟨⟨_, EO.exp md.ev h (tot_meas hM p.pot hN y) fun ω G => tot_bd hc h1 h2 p.c17 p.pot hN hy ω G⟩, fun a => LO.of5 (by linarith [hc.k, le_max_right c.Ccl 0]) (p.lab a).1 hy, sF' hM hc h1 p⟩
/-- **(C22)**, abstract -/
theorem C22_abs (hM : Mod6 M mG Ki ok g agree c C₅ R₀) (hc : c.Ok) (h1 : 1 ≤ R₀) (h2 : 2 * c.C4 ≤ R₀) {j : ℕ} {U : Pot M} {F : Fam M g} (p : Pre5 mG ok agree c R₀ j U F) (hN : ∀ a, (U.sup a).Nonempty) (md : Md5 M mG g agree c.ys) {y : Fin 4 → ℝ}
    (hy : ‖(fun i => (y i : ℂ) : Fld)‖ ≤ c.del R₀ j) (hw : ∀ ω, M.w (fun i => (y i : ℂ)) ω = (‖M.w (fun i => (y i : ℂ)) ω‖ : ℂ)) (hT : TopC M g U y c.r₀ (c.Rj R₀ (j - 1)) c.Ccl c.ccl) :
    ∃ Z : ℝ, 0 ≤ Z ∧ FH.C.Zper M g U (fun i => (y i : ℂ)) = Z ∧ ‖Zrep U F (fun i => (y i : ℂ)) - Z‖ ≤ Z * (Real.exp (Fintype.card M.Cell * Real.exp (-(c.lam R₀ j * 2 ^ j))) - 1) := by
  obtain ⟨⟨K, hE⟩, hS⟩ := abs_pre hM hc h1 h2 p hN md hy
  have hr : ∀ a i, c.r₀ ≤ (F.lab a).r i ∧ (F.lab a).r i ≤ c.Rj R₀ (j - 1) := fun a i => by
    obtain ⟨r1, r2⟩ := (p.lab a).2.2.2.2.2 i
    refine ⟨r1, r2.trans ?_⟩
    have ϱ := hc.r.2.2.1
    cases j with
    | zero => exact div_le_self (Rj0 hc h1 0).le (by linarith)
    | succ n => rw [Nat.add_sub_cancel, div_le_iff₀ (by linarith)]; unfold Cst.Rj; rw [pow_succ]; linarith
  have κ0 : 0 ≤ c.κ := by linarith [hc.k, le_max_right c.Ccl 0]
  have bb := bk_sum (lam0 hc h1 j) p.B (m₀ := 2 ^ j) (fun a => by exact_mod_cast (p.lab a).2.1) (fun a => (p.lab a).1.A0) fun a => (p.lab a).1.conn.1
  obtain ⟨t, h⟩ := top_sum hM md.ev hT hE hS (by linarith [hc.pos.2.2.1]) (by linarith [hc.k, le_max_left c.Ccl 0]) (by linarith [hc.c0.1, hc.c0.2]) (fun a => TL.of5 κ0 (p.lab a).1 (hr a) hy) (by positivity) bb
  have e : FH.C.Zper M g U (fun i => (y i : ℂ)) = ((Zn M g U (fun i => (y i : ℂ))).toReal : ℂ) := by
    let f : M.Hist → ℝ := fun ω => ‖M.w (fun i => (y i : ℂ)) ω‖ * Real.exp (U.tot (fun i => (y i : ℂ)) ω ∅).re
    have ef : ∀ ω, M.w (fun i => (y i : ℂ)) ω * Complex.exp (U.tot (fun i => (y i : ℂ)) ω ∅) = (f ω : ℂ) := fun ω => by
      have im : (U.tot (fun i => (y i : ℂ)) ω ∅).im = 0 := by
        have s := (val_sum hc h1 p.c17 p.pot hN hy ω ∅).of_norm
        show (∑' a, U.val a ω ∅ _).im = 0
        rw [Complex.im_tsum s]; simp only [(p.pot _).2.2.2.2.1]; exact tsum_zero
      have t : U.tot (fun i => (y i : ℂ)) ω ∅ = (((U.tot (fun i => (y i : ℂ)) ω ∅).re : ℝ) : ℂ) := Complex.ext rfl (by simpa using im)
      rw [hw ω, t, ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    unfold FH.C.Zper Zn
    simp only [ef]
    rw [integral_complex_ofReal, integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => by positivity) ?_]
    have m1 : Measurable fun ω => M.w (fun i => (y i : ℂ)) ω * Complex.exp (U.tot (fun i => (y i : ℂ)) ω ∅) := hE.meas.comp (measurable_id.prodMk measurable_const)
    simp only [ef] at m1
    exact (Complex.measurable_re.comp m1).aestronglyMeasurable
  rw [e] at h
  exact ⟨_, ENNReal.toReal_nonneg, e, h⟩
end gen
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
/-- the weight is non-negative at real fields -/
theorem wC_nn (P : Params) {hor : Bool} {y : FHG.Fld} (hy : y.hor = hor) (hs : |y.s| ≤ 1 / 2) (ω : (pmC d J P hor).Hist) : (pmC d J P hor).w (FH.W.cx y) ω = (‖(pmC d J P hor).w (FH.W.cx y) ω‖ : ℂ) := by
  have e : (pmC d J P hor).w (FH.W.cx y) ω = ((FH.PD.wR P d J y ω.1 : ℝ) : ℂ) := FH.PD.wT_wR P hor d J y hy ω.1
  have n : 0 ≤ FH.PD.wR P d J y ω.1 := by unfold FH.PD.wR; exact mul_nonneg (Finset.prod_nonneg fun i _ => FH.PD.taR_nn P d y hs _) (Real.exp_pos _).le
  rw [e, Complex.norm_real, Real.norm_of_nonneg n]
/-- **(C22) for the exact trace** at stage `k ≤ i+1` of the definite prefix on the torus `d × d × J` -/
theorem C22_pmC {D : Local} (hD : D.Good) (b : SBas D) {ε : ℝ} (hε : 0 < ε) (P : Params) (hP : P.τ = D.τ) (hor : Bool) (hev : Even d) (hd : 4 ≤ d) {c : Cst} {C₅ R₀ : ℝ} (hc : c.Ok) (th : Th c C₅ R₀) (h4 : 69984 * c.Cv ^ 2 ≤ c.C4)
    {ok : Finset (RC d J) → Finset (MkB d J) → Prop} {g : ℝ} (hM : Mod6 (pmC d J P hor) (mGB d J) KiB ok g agB c C₅ R₀) (hk : OkC (M := pmC d J P hor) ok) (i : ℕ) (hper : 200 * c.Rj R₀ i ≤ (pmC d J P hor).per)
    (hl : ∀ k ≤ i, LCrS (pmC d J P hor) ok g (c.Rj R₀ k) (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 c.r₀ c.K c.Ccl c.ccl c.Clow)
    (pr : ∀ k ≤ i + 1, Pre5 (mGB d J) ok agB c R₀ k (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).2)
    {k : ℕ} (hki : k ≤ i + 1) {y : FHG.Fld} (hy : y.hor = hor) (hyk : ‖FH.W.cx y‖ ≤ c.del R₀ k)
    (hT : TopC (pmC d J P hor) g (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 ![y.b1, y.b2, y.v, y.s] c.r₀ (c.Rj R₀ (k - 1)) c.Ccl c.ccl) :
    ∃ Z : ℝ, 0 ≤ Z ∧ FH.C.Zper (pmC d J P hor) g (stage c R₀ (famC (F0B b ε P hor d J c.κ g)) k).1 (FH.W.cx y) = Z ∧
      |FH.P.ZexP D ε P.μ P.ν d J y g - Z| ≤ Z * (Real.exp (Fintype.card (RC d J) * Real.exp (-(c.lam R₀ k * 2 ^ k))) - 1) := by
  have md := md5C (d := d) (J := J) (hP ▸ hD.τpos.le) hor hM.rate.1 hM.rate.2 hc.s.2.2
  have hs : |y.s| ≤ 1 / 2 := by
    have h : ‖FH.W.cx y 3‖ ≤ 1 / 8 := (norm_le_pi_norm _ 3).trans (hyk.trans ((dl0 hc th.h1 k).trans hc.s.2.2))
    have e : FH.W.cx y 3 = ((y.s : ℝ) : ℂ) := rfl
    rw [e, Complex.norm_real, Real.norm_eq_abs] at h; linarith
  have ey : (fun i => ((![y.b1, y.b2, y.v, y.s] i : ℝ) : ℂ) : Fld) = FH.W.cx y := by funext i; fin_cases i <;> rfl
  have tr := trace_all hD b hε P hP hor hev hd hc th h4 hM hk i hper hl (fun k hk => pr k (hk.trans (Nat.le_succ i))) hki hy hyk
  obtain ⟨Z, z0, z1, z2⟩ := C22_abs hM hc th.h1 th.h2 (pr k hki) (stage_ne hM hc th.h1 _ k) md (y := ![y.b1, y.b2, y.v, y.s]) (by rw [ey]; exact hyk) (by rw [ey]; exact wC_nn P hy hs) hT
  rw [ey] at z1 z2
  refine ⟨Z, z0, z1, ?_⟩
  rw [tr, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at z2
  exact z2
end FH.PF.CN
#print axioms FH.PF.CN.C22_abs
#print axioms FH.PF.CN.C22_pmC

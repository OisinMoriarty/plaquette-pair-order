/-
FH.HX_WZT: **`CutT`** (Lemma B.7(2) for a torus cut into boxes, with the passage from the prefix at `d` to the prefix at `R`) from (LC) at rate 0, (C17) and Theorem C.11, hence from `PartBC` (Proposition C.10, Theorem B.10(2) at rate 0,
C.11(c)); for a prefix without such properties the claim is not a consequence of (A1). No axioms, no `sorry`.
-/
import FH.HX_WZR
import FH.W_All
import FH.HX_WZD
import FH.R5_All
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.HX.Cu
open FHGR.U FHGR.U.W FHGR
open FHG hiding PotOkM
open FH.T (pull)
local notation "er" => ENNReal.ofReal
/-- two potentials that differ by at most `a` on the cube -/
theorem Zo_tail (P : Params) (g : ℝ) (b : Fin 3 → ℝ) {Φ Φ' : FHG.MPot} {a : ℝ} {Q : Box} (h : ∀ x, FHG.PhiOnM Φ Q .open_ [] x ≤ FHG.PhiOnM Φ' Q .open_ [] x + a) (lam : Record) :
    FHG.Zo P g b Φ .open_ Q lam ≤ er (Real.exp a) * FHG.Zo P g b Φ' .open_ Q lam := by
  unfold FHG.Zo FHG.ZoF FHG.kernelF
  simp only [mul_one]
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_mono fun ts => FH.T.weight_tail P g b h Q lam.wlo lam.whi lam.timed ts ev
variable [Item3]
/-- the difference of two potentials has incidence at most `B` -/
def IncL (Φ Φ' : FHG.MPot) (B : ℝ) : Prop := ∃ β : Finset Cell → ℝ, (∀ X h mk, |Φ X h mk - Φ' X h mk| ≤ β X) ∧ ∀ (z : Cell) (S : Finset (Finset Cell)), (∀ X ∈ S, z ∈ X) → ∑ X ∈ S, (1 + (cdiam X : ℝ)) ^ 6 * β X ≤ B
theorem IncL.trans {Φ Φ' Φ'' : FHG.MPot} {a b : ℝ} (h : IncL Φ Φ' a) (h' : IncL Φ' Φ'' b) : IncL Φ Φ'' (a + b) := by
  obtain ⟨β, h1, h2⟩ := h; obtain ⟨β', h3, h4⟩ := h'
  refine ⟨fun X => β X + β' X, fun X h mk => (abs_sub_le _ (Φ' X h mk) _).trans (add_le_add (h1 X h mk) (h3 X h mk)), fun z S hS => ?_⟩
  simp only [mul_add]; rw [Finset.sum_add_distrib]; exact add_le_add (h2 z S hS) (h4 z S hS)
/-- the open potentials of the cube of the torus -/
theorem IncL.tb {Φ Φ' : FHG.MPot} {B : ℝ} {e e' : ℝ} (h1 : FHGR.U.PotOkM e Φ) (h2 : FHGR.U.PotOkM e' Φ') (h : IncL Φ Φ' B) {d : ℕ} (hd : 0 < d) (x : History) :
    |FHG.PhiOnM Φ (tbox d d) .open_ [] x - FHG.PhiOnM Φ' (tbox d d) .open_ [] x| ≤ (d:ℝ) ^ 3 * B := by
  classical
  obtain ⟨β, b1, b2⟩ := h
  have b0 : ∀ X, 0 ≤ β X := fun X => (abs_nonneg _).trans (b1 X x [])
  obtain ⟨s1, s2⟩ := FH.HX.Sh.supp_sum b0 b2 (tcells d d)
  have ct : ((tcells d d).card : ℝ) = (d:ℝ) ^ 3 := by simp [tcells, tbox, Box.sites]; ring
  rw [ct] at s2
  have q1 : (tbox d d).t1 = d := by simp [tbox, Box.t1, hd]
  rw [phi_eq, phi_eq, ← (sl_sum h1.toPotOkM _ _ _ _).tsum_sub (sl_sum h2.toPotOkM _ _ _ _)]
  have key : ∀ X, |(if sl (tbox d d) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ x) (mk .open_) - (if sl (tbox d d) .open_ X then (1 : ℝ) else 0) * Φ' X (hs .open_ x) (mk .open_)| ≤ if ∃ z ∈ tcells d d, z ∈ X then β X else 0 := fun X => by
    rcases X.eq_empty_or_nonempty with rfl | hX
    · rw [h1.empty, h2.empty]; simp only [mul_zero, sub_zero, abs_zero]; split_ifs; exacts [b0 _, le_rfl]
    by_cases h : sl (tbox d d) .open_ X
    · obtain ⟨z, hz, c1, c2, c3⟩ := sl_cells h hX
      have hm : z ∈ tcells d d := by
        rw [q1] at c3
        refine Finset.mem_product.2 ⟨c1, Finset.mem_Ico.2 ⟨?_, by exact_mod_cast c3⟩⟩
        have c2 : (0:ℝ) < z.2 + 1 := c2
        have : (0:ℤ) < z.2 + 1 := by exact_mod_cast c2
        omega
      rw [if_pos h, one_mul, one_mul, if_pos (⟨z, hm, hz⟩ : ∃ z ∈ tcells d d, z ∈ X)]
      exact b1 _ _ _
    · rw [if_neg h, zero_mul, zero_mul, sub_zero, abs_zero]; split_ifs; exacts [b0 X, le_rfl]
  have sd := Summable.of_nonneg_of_le (fun X => abs_nonneg _) key s1
  have := norm_tsum_le_tsum_norm (f := fun X => (if sl (tbox d d) .open_ X then (1 : ℝ) else 0) * Φ X (hs .open_ x) (mk .open_) - (if sl (tbox d d) .open_ X then (1 : ℝ) else 0) * Φ' X (hs .open_ x) (mk .open_)) (by simpa only [Real.norm_eq_abs] using sd)
  simp only [Real.norm_eq_abs] at this
  exact this.trans ((sd.tsum_le_tsum key s1).trans s2)
set_option maxHeartbeats 1000000 in
/-- **the prefixes at two sides** `s ≤ D` (Theorem C.11, (C21)), cell by cell; as `c11tl_of`, for sides that need not be multiples of `b₀` -/
theorem tail_inc {rk : FHG.RankRule} {M : FHG.Model} (h0 : LC0S rk M) (h10 : C10zS rk M) (hc : C11preS rk M) : ∀ F : FHG.Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : FHG.Thr, ∃ S0 : ℝ, 1 ≤ S0 ∧ ∀ q : FHG.Par, ∀ D s μ m,
    S0 ≤ s → s ≤ D → InI M F q D μ → Sub M q.ε μ m → FHGR.U.SPr rk M F q t s₀ μ m D → ∃ B, (s:ℝ) ^ 3 * B ≤ 1 / 100 ∧ IncL (Pref M F q μ D) (Pref M F q μ s) B := by
  obtain ⟨Cl, hCl, h0⟩ := h0
  intro F hF hτ s₀
  obtain ⟨t1, h0⟩ := h0 F hF hτ s₀
  obtain ⟨C17c, t2, h10⟩ := h10 Cl hCl F hF hτ
  obtain ⟨d1, hd⟩ := FHGR.log_small F.M
  obtain ⟨S0, S1, hS⟩ := stage_sum (C := C17c) (ν := F.νt) (ρ := F.rh) (a := F.M) hF.s.1 hF.s.2.1 (by linarith [hF.s.2.2.2.1])
  refine ⟨t1.sup t2, max S0 d1, S1.trans (le_max_left _ _), fun q D s μ m hs hD hμ hsb hp => ?_⟩
  obtain ⟨hq, hin⟩ := hp
  have sS : S0 ≤ s := (le_max_left _ _).trans hs
  have sp : 1 ≤ s := S1.trans sS
  have D1 : 1 ≤ D := sp.trans hD
  have g := hF.x.gap.2.trans (min_le_right _ _)
  have g0 := hF.x.gap.1
  have lc := lc_all h0 hq.left D1 hμ hsb (hin.mono (by have := hd D (((le_max_right _ _).trans hs).trans hD); nlinarith))
  have R0 : 0 < q.R₀ := (Real.exp_pos _).trans_le (hq.r.trans hq.R.1)
  have J12 := Jd_mono (q := q) hF.ok R0 (by linarith) hD
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le J12
  set j0 := Jd F q s with hj0
  have Re : ∀ k, Rj F q (j0 + k) = Rj F q j0 * F.rh ^ k := fun k => by unfold Rj; rw [pow_add]; ring
  have rj : 0 < Rj F q j0 := mul_pos R0 (pow_pos (by linarith [hF.s.2.1]) _)
  have rh := lt_trans one_pos hF.s.2.1
  have step : ∀ k ≤ n, IncL (M.pref F q μ (j0 + k) FHG.Fld.zero 0) (M.pref F q μ j0 FHG.Fld.zero 0) (∑ i ∈ Finset.range k, |C17c| * (Rj F q j0 * F.rh ^ i) ^ (15 : ℝ) * Real.exp (-((Rj F q j0 * F.rh ^ i) ^ F.νt))) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨fun _ => 0, fun X h mk => by simp, fun z S _ => by simp⟩
    | succ k ih =>
      intro hk
      obtain ⟨β, b1, b2⟩ := h10 _ hq.right μ m D (j0 + k) 0 D1 hμ hsb le_rfl zero_le_one fun i hi => lc i (by omega)
      rw [Finset.sum_range_succ, add_comm (∑ i ∈ Finset.range k, _)]
      exact IncL.trans ⟨β, b1, fun z S h => (b2 z S h).trans (by
        rw [Re k]
        have rp : 0 < Rj F q j0 * F.rh ^ k := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) (Real.exp_pos _).le)⟩ (ih (by omega))
  refine ⟨_, ?_, by have := step n le_rfl; rw [← hn] at this; exact this⟩
  have H := hS s sS _ (Rj_mem hF R0 s).le n
  have nn : 0 ≤ ∑ i ∈ Finset.range n, |C17c| * (Rj F q j0 * F.rh ^ i) ^ (15 : ℝ) * Real.exp (-((Rj F q j0 * F.rh ^ i) ^ F.νt)) := Finset.sum_nonneg fun i _ => by positivity
  refine le_trans ?_ H
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ nn
  have : s ^ 3 ≤ (s + 128) ^ 3 := by gcongr; linarith
  have : 0 ≤ (s + 128) ^ 3 := by positivity
  linarith
set_option maxHeartbeats 1000000 in
theorem cutT_of {rk : FHG.RankRule} {M : FHG.Model} (hM : M.Ok) (h0 : LC0S rk M) (h10 : C10zS rk M) (hc : C11preS rk M) : FHGR.U.CutT rk M := by
  intro F hF hτ s₀
  obtain ⟨t1, d1, h1⟩ := c11D_of hM h0 hc F hF hτ s₀
  obtain ⟨t2, L0, -, h2⟩ := tail_inc h0 h10 hc F hF hτ s₀
  obtain ⟨t4, Cc, hCc, h4⟩ := cutN_all M F hF hτ
  have τ0 := F.X.P₀.hτ
  refine ⟨(t1.sup t2).sup t4, Cc + 57 + 4224 * F.X.P₀.τ, by positivity, fun f hf => ?_⟩
  refine ⟨max (max d1 1) (max (max d1 L0) 2 / f), fun q μ m R d b hR hp hI hs hb hev hfd hdR => ?_⟩
  simp only [max_le_iff] at hR
  obtain ⟨⟨r1, r3⟩, r5⟩ := hR
  rw [div_le_iff₀ hf] at r5
  have dd : max (max d1 L0) 2 ≤ (d : ℝ) := by linarith
  have d2 : (2:ℝ) ≤ d := (le_max_right _ _).trans dd
  have d2' : 2 ≤ d := by exact_mod_cast d2
  have qo := hp.1
  have mono : ∀ s, 0 < s → s ≤ R → InI M F q s μ := fun s h0 h => InI.mono hF hM qo.e0.1 h0 h hI
  have pd := h1 q d (((le_max_left _ _).trans (le_max_left _ _)).trans dd) (SPrAll.mono hF ⟨qo.left.left, hp.2⟩ hdR) μ m (mono d (by linarith) hdR) hs
  have pR := h1 q R r1 ⟨qo.left.left, hp.2⟩ μ m hI hs
  have g := hF.x.gap.2.trans (min_le_right _ _)
  have g' := hF.x.gap.1
  obtain ⟨B, hB, tl⟩ := h2 q R d μ m (((le_max_right _ _).trans (le_max_left _ _)).trans dd) hdR hI hs ⟨qo.left.right, fun s s1 s2 => by
    have s0 : 0 < s := by have : 1 ≤ q.Df := qo.Df.2
                          have s1 : 3 / 2 * q.Df ≤ s := s1
                          linarith
    exact hp.2.1 s μ m s1 s2 (mono s s0 (s2.trans (by nlinarith))) hs, hp.2.2 R μ m r3 hI hs⟩
  refine ⟨FH.P.Zper_pos _ _ _ _ b, FH.P.Zper_fin pd.toPotOkM _ _ _ _ b, fun n a1' a2' a3' hdiv => ?_⟩
  have qlen : (tbox d d).len = d := by simp only [tbox]; rw [if_pos (by omega)]
  have op := tor_open d2' (P := prm M F q μ m) le_rfl zero_le_one hb pd
  refine op.trans ?_
  have hs' : SS (prm M F q μ m) 0 b (Pref M F q μ d) (tbox d d) ≤ er (Real.exp 1) * (er (Real.exp (Cc * (n.1 + n.2.1 + n.2.2) * R ^ 2)) * ∏ i ∈ grid n, So M F q μ m R 0 b (gbox (tbox d d) a1' a2' a3' i)) := by
    refine iSup₂_le fun lam hl => ?_
    refine (Zo_tail _ _ _ (a := 1) (Φ' := Pref M F q μ R) (fun x => ?_) lam).trans (mul_le_mul_left' ?_ _)
    · have := (abs_le.1 (tl.tb pR pd (show 0 < d by omega) x)).1; linarith
    · exact h4 q qo.right μ m R 0 b (tbox d d) lam .open_ n a1' a2' a3' r3 hI pR hb le_rfl zero_le_one ⟨hl, trivial⟩ hdR hdR (by rw [qlen]; exact hdR) (by rw [qlen]; exact hdiv)
  refine (mul_le_mul_left' hs' _).trans ?_
  rw [← mul_assoc, ← mul_assoc, er_exp, er_exp]
  refine mul_le_mul_right' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _
  have N1 : (1:ℝ) ≤ (n.1:ℝ) + n.2.1 + n.2.2 := by
    have := hdiv.n0; have h : 1 ≤ n.1 + n.2.1 + n.2.2 := by omega
    exact_mod_cast h
  have τe : (prm M F q μ m).τ = F.X.P₀.τ := rfl
  rw [τe]
  have dR : (d:ℝ) ^ 2 ≤ R ^ 2 := by gcongr
  have R2 : (1:ℝ) ≤ R ^ 2 := one_le_pow₀ r3
  have x1 : (56 + 4224 * F.X.P₀.τ) * (d:ℝ) ^ 2 + 1 ≤ (57 + 4224 * F.X.P₀.τ) * R ^ 2 := by nlinarith
  have x2 : (57 + 4224 * F.X.P₀.τ) * R ^ 2 ≤ (57 + 4224 * F.X.P₀.τ) * R ^ 2 * ((n.1:ℝ) + n.2.1 + n.2.2) := le_mul_of_one_le_right (by positivity) N1
  linarith
/-- the field `cutT` from the fields of Parts B and C -/
theorem cutT_field {rk₀ : FH.B.RankRule} {M : FHG.Model} (h : PartBC rk₀ M) (hM : M.Ok) (pb : Pbd M) : FHGR.U.CutT (pull (FH.W.rkF rk₀)) M :=
  cutT_of hM (field_lc0 h pb) (field_c10z h) (field_c11 h)
theorem cutT_modelP {D : FH.HI.Local} (hD : D.Good) {pref} {rk₀ : FH.B.RankRule} (h : PartBC rk₀ (FH.P.modelP D pref)) : FHGR.U.CutT (pull (FH.W.rkF rk₀)) (FH.P.modelP D pref) := by
  obtain ⟨p1, -, -, -, -, -, -, -⟩ := FH.P.modelP_fields hD pref
  exact cutT_field h p1 (FH.P.modelP_cond hD pref (FH.HX.Pm.G_1_modelP hD pref) FH.HX.Pm.G_4_proof).1
end FH.HX.Cu
#print axioms FH.HX.Cu.cutT_of
#print axioms FH.HX.Cu.cutT_modelP

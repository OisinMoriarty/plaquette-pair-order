/-
FH.R7_D4d: **Theorem D.4 (l. 3139) is proved** for the encoded statements: `termAtG` (Part G, `FHGR.U.TermAt`), `termAtF` (Part F, `FH.U.TermAt`), for every potential with (A1), every `H`, every tilt; and the field `d4` of the list: `d4_proof`.
With the old encoding (no cap order in test 3) both are false (`FH.S6.not_d4`). No axioms, no `sorry`.
-/
import FH.R7_D4c
import FH.R5_Item3
import FH.PB_All
import FH.HX_RA
import FH.HX_A1z
import FH.HX_TZP
import FH.HX_SF
import FH.HX_WR
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R7
open FH FH.Fin

theorem b_le {P : Params} (hγ : 0 ≤ P.γ) {s : ℝ} (hs : 1 ≤ s) {H : ℝ≥0∞} {b : Fin 3 → ℝ} (h : FHG.B10 P s H b) (i : Fin 3) : |b i| ≤ 1 := by
  have h1 : FHG.n3 b ≤ s ^ (-P.γ) := le_trans h (min_le_left _ _)
  have h2 : s ^ (-P.γ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith)
  have h3 : |b i| ≤ FHG.n3 b := by
    unfold FHG.n3; rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => b i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  linarith
theorem zo_kernel (P : Params) (g : ℝ) (b : Fin 3 → ℝ) (Φ : FHG.MPot) (ext : FHG.ExtM) (Q : Box) (lam : Record) : FHG.Zo P g b Φ ext Q lam = kernel P g b (FHG.PhiOnM Φ Q ext []) Q lam.wlo lam.whi lam.timed := by
  unfold FHG.Zo FHG.ZoF FHG.kernelF kernel; simp only [mul_one]
/-- **Theorem D.4, Part G** -/
theorem termAtG [FHGR.U.Item3] {P : Params} (hP : Pok P) {s : ℝ} (hL : Lg P.τ P.σ s) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε Φ) {C : ℝ} (hC : 300 ≤ C) : FHGR.U.TermAt P Φ C s := by
  intro Q H Ha b lam ext hQ hs _ h9 h10 had _
  subst hs
  have s1 := hL.s3
  have l1 : 1 ≤ Q.len := by rw [hQ.2.2.2]; linarith
  have v0 : 0 ≤ Q.vol := by unfold Box.vol; have := Q.hlen; positivity
  have k := kernel_ge hP hL hQ h9.2 (fun h => top_le_iff.1 (h ▸ h9.2)) (b_le hP.γ (by linarith) h10) had.1 (Φ := FHG.PhiOnM Φ Q ext []) fun h => by
    have := (abs_le.1 (FH.HX.Ex.phi_bdG hΦ h0 l1 ext [] h)).1
    have : ε * (3 * Q.vol) ≤ 1 * (3 * Q.vol) := mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  rw [← zo_kernel] at k
  refine le_trans (EReal.coe_le_coe_iff.2 (neg_le_neg ?_)) k
  exact mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (by linarith) _)
/-- **Theorem D.4, Part F** -/
theorem termAtF [FHGR.U.Item3] {P : Params} (hP : Pok P) {s : ℝ} (hL : Lg P.τ P.σ s) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {Φ : FHG.MPot} (hΦ : FHGR.U.PotOkM ε Φ) {C : ℝ} (hC : 300 ≤ C) : FH.U.TermAt P Φ C s := by
  intro Q H Ha b lam ext hQ hs hH h9 h10 had hext
  obtain ⟨e, rfl⟩ : ∃ x, FH.T.tX x = ext := ⟨_, FH.T.tX_sX ext⟩
  have := termAtG hP hL h0 h1 hΦ hC Q H Ha b lam e hQ hs hH h9 h10 had (FH.T.U.extOk_iff.2 hext)
  unfold FHG.Zo at this; rw [← FH.T.zoF_eq] at this; exact this

section
open FHG FH.HI FH.HR FH.T.U FH.HX FH.P FH.R5
/-- the parameters of the list satisfy `Pok` -/
theorem pok_of {T : FH.R5.Tl} {F : Fix3} (good : Itm T F) {M : Model} {q : Par} {μ m : ℝ} (hμ : |μ| ≤ 1) (hν : |2 * m - 1| ≤ 1 / 4) : Pok (prm M F q μ m) := by
  have x := good.ok.x
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := x.g11
  exact { σ := g1, γ := by show 0 ≤ F.X.P₀.γ; linarith [x.g12.2.2], θ := by show 0 ≤ F.X.P₀.θ₁; linarith, ζ := by show F.X.P₀.ζ ≤ 1; linarith [x.g10], ξ := by show F.X.P₀.ξ₁ ≤ 1 + 4 * F.X.P₀.σ; linarith [x.g4], μ := hμ, ν := hν, h := good.h0le }
/-- **the field `d4` of the list is a theorem**, for every good plaquette, every admissible `T` and every prefix -/
theorem d4_proof {D : Local} (hD : D.Good) {T : FH.R5.Tl} (hT : T.Ok) (pref) :
    ∀ F : Fix3, @FHGR.U.Adm3 (item3 T) F → F.X.P₀.τ = D.τ → ∃ s₀ t, D4all (modelP D pref) F t s₀ := by
  letI := item3 T
  intro F aF hτ
  have good : Itm T F := by have := aF; unfold FHGR.U.Adm3 at this; exact this
  have hM := modelP_Ok hD pref
  obtain ⟨gX, Cn, Kn, em, hem, hn⟩ := near_of_TieS hD le_rfl (modelP_TieS D pref) (FH.HX.Pm.G_1_modelP hD pref) FH.HX.Pm.G_4_proof
  obtain ⟨Cs, hCs, ps, hps, st⟩ := FH.T.stdN_of hM hem hn
  obtain ⟨ts, st⟩ := st F good.ok hτ
  have x := good.ok.x
  obtain ⟨s₀, hs₀⟩ := lg_ev F.X.P₀.τ x.g11.1
  have cμ0 : 0 < (modelP D pref).cμ := hM.pos.2.2.2.2
  refine ⟨s₀, ts.sup ⟨max (16 * Cs) (2 * (modelP D pref).cμ), fun _ _ _ _ => 0, 1, one_pos⟩, fun q hq D' μ m hD' I hm Φ hΦ s hs => ?_⟩
  have h2 := hq.right.Df.1
  have h3 := hq.e0.2.2
  have h4 := hq.e0.1
  have small : ∀ c, c ≤ max (16 * Cs) (2 * (modelP D pref).cμ) → c * q.ε₀ ≤ 1 := fun c hc => (mul_le_mul_of_nonneg_right (hc.trans h2) h4.le).trans (by linarith)
  have hμ : |μ| ≤ 1 := by
    have k : D' ^ (-F.δμ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hD' (by
      have : 0 ≤ F.δμ := by show 0 ≤ F.X.P₀.γ / 2; linarith [x.g12.2.2, x.g11.1, x.g11.2.2.2.2.1]
      linarith)
    have := small _ (le_max_right _ _)
    have h5 : (modelP D pref).cμ * q.ε₀ * D' ^ (-F.δμ) ≤ (modelP D pref).cμ * q.ε₀ := mul_le_of_le_one_right (by positivity) k
    exact le_trans I (by linarith)
  have hν : |2 * m - 1| ≤ 1 / 4 := by
    have h1 := (st q hq.left D' μ m hD' I hm).2.1
    have := small _ (le_max_left _ _)
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (by norm_num) two_ne_zero).1 (h1.trans (by linarith))
  exact termAtG (P := prm (modelP D pref) F q μ m) (pok_of good hμ hν) (hs₀ s hs) h4.le (hq.e0.2.1.trans (Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg q.Λ]))) hΦ ((hT.C4 _).trans good.c4)
end
#print axioms termAtG
#print axioms termAtF
#print axioms d4_proof
end FH.R7

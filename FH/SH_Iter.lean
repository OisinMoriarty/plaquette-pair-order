/-
FH.SH_Iter: **the coarse grid of Lemma D.20 with gluing** (`grid`): a lower bound for the cells of level `e`, for ALL records that satisfy `Nd`, gives a lower bound for the root. The sum over the raw tiles is divided among the cells
without repetition (`rs_ch`). Induction over the halvings; no choice of common crossing times is needed. No axioms, no `sorry`.
-/
import FH.SH_Step
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {Pal : Palette} {P₀ : Params} {c : DConst} {Q₀ : Box} {l₀ : Record} {G : Finset ℝ} {δ An : ℝ} {e i : ℕ} {W : Box} {r : Record} {I : Finset Face} {u : Face → ℝ} {em : Tile → Tile}
/-- bound of the fluxes of coarse tiles after `i` steps -/
def Ys (Y : ℝ) : ℕ → ℝ | 0 => Y | i + 1 => 100 * Ys Y i + 8
theorem Ys_nn {Y : ℝ} (h : 0 ≤ Y) : ∀ i, 0 ≤ Ys Y i | 0 => h | i + 1 => by have := Ys_nn h i; show 0 ≤ 100 * Ys Y i + 8; linarith
theorem Ys_mono {Y : ℝ} (h : 0 ≤ Y) : Monotone (Ys Y) := monotone_nat_of_le_succ fun i => by have := Ys_nn h i; show Ys Y i ≤ 100 * Ys Y i + 8; linarith
open Classical in
/-- a sum over the raw tiles of the box, of global level at least `e` -/
def RS (B : ℕ) (e i : ℕ) (g : Tile → ℝ) (W : Box) (I : Finset Face) (em : Tile → Tile) : ℝ := ∑ T ∈ (allTiles B W).filter (fun T => T.f ∈ I ∧ e ≤ T.j + i), g (em T)
theorem rs_ch (hb : Big W) {B : ℕ} (hB : 0 < B) (hs : 2 * (B : ℝ) ≤ W.s) {g : Tile → ℝ} (hg : ∀ T, 0 ≤ g T) :
    ∑ v, RS B e (i + 1) g (ch W v) (IF v ∩ I) (fun T => em (emb v T)) ≤ RS B e i g W I em := by
  classical
  unfold RS
  rw [Finset.sum_sigma']
  have inj : Set.InjOn (fun q : Σ _ : V8, Tile => emb q.1 q.2) ((Finset.univ : Finset V8).sigma fun v => (allTiles B (ch W v)).filter fun T => T.f ∈ IF v ∩ I ∧ e ≤ T.j + (i + 1)) := by
    rintro ⟨v, T⟩ h ⟨v', T'⟩ h' he
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_inter] at h h'
    obtain ⟨-, t1⟩ := mem_allTiles h.2.1; obtain ⟨-, t2⟩ := mem_allTiles h'.2.1
    obtain ⟨rfl, rfl⟩ := emb_inj hb (mem_tilesAt_D.1 t1).2 (mem_tilesAt_D.1 t2).2 (mem_IF.1 h.2.2.1.1) (mem_IF.1 h'.2.2.1.1) he
    rfl
  rw [← Finset.sum_image (f := fun T => g (em T)) inj]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun T hT => ?_) fun T _ _ => hg _
  obtain ⟨⟨v, T'⟩, h, rfl⟩ := Finset.mem_image.1 hT
  simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_inter] at h
  simp only [Finset.mem_filter]
  exact ⟨emb_mem hB hs v h.2.1, by rw [emb_f]; exact h.2.2.1.2, by rw [emb_j]; omega⟩
set_option maxHeartbeats 1000000 in
/-- **the grid** -/
theorem grid {S : State} (hS : MOk P₀ c S) (hE : Supp S.Φ) (hKO : KOk S.P c c.k₀) (hfit : Pal.Fits S.P.B) (hnum : 2 * (S.P.B ^ 2 + 16) ≤ Pal.N) {Y M A0 b : ℝ} {g : Tile → ℝ}
    (hs : 2 * (S.P.B : ℝ) ≤ Q₀.s / 2 ^ e) (hfit0 : Pal.lo Pal.N ≤ Q₀.len / 2 ^ lastLevel S.P.B Q₀.s) (hY : 0 ≤ Y) (hAn : (1 + 24 * Ys Y e) / (Q₀.s / 2 ^ e) ^ 2 ≤ An) (hsm : An ≤ 1 / 64)
    (hδ0 : 0 < δ) (hδ : δ ≤ Pal.gap) (hcap : 4 * δ * ((G.card : ℝ) + M + (e + 1) * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2) + 1) ≤ Pal.len) (hb : 0 ≤ b) (hg : ∀ T, 0 ≤ g T)
    (hleaf : ∀ W r I u em, Nd Pal S.P c Q₀ l₀ G δ (Ys Y e) An (M + e * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2)) e e W r I u em → lower (S.P.p * W.vol - A0 - b * RS S.P.B e e g W I em) (Zfree S 0 .open_ W r)) :
    ∀ k i, i + k = e → 0 < k → ∀ W r I u em (ext : Ext), Nd Pal S.P c Q₀ l₀ G δ (Ys Y i) An (M + i * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2)) e i W r I u em → ext.ok W r →
      lower (S.P.p * W.vol - (8 ^ k * (A0 + (288 * Q₀.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log δ|))) - (288 * Q₀.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log δ|))) - b * RS S.P.B e i g W I em) (Zfree S 0 ext W r) := by
  classical
  have b8 := B8 hS.d1
  have hBp : 0 < S.P.B := by have : (0:ℝ) < S.P.B := by linarith
                             exact_mod_cast this
  have q0 : 0 < Q₀.s := by
    by_contra hc; push_neg at hc
    have : Q₀.s / 2 ^ e ≤ 0 := div_nonpos_of_nonpos_of_nonneg hc (by positivity)
    linarith
  set K1 := 8 * ((S.P.B : ℝ) ^ 2 + 8) with hK1
  have hK0 : 0 ≤ K1 := by positivity
  set lg := |Real.log (S.P.τ / 2)| + |Real.log δ| with hlg
  have lg0 : 0 ≤ lg := by positivity
  set Λ := 288 * Q₀.s ^ 2 + K1 * Q₀.s ^ 2 * lg with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  intro k
  induction k with
  | zero => intro i _ h; exact absurd h (lt_irrefl _)
  | succ k ih =>
    intro i hik _ W r I u em ext n he
    have hWs := n.s
    have hWe : Q₀.s / 2 ^ e ≤ W.s / 2 := by
      rw [hWs, div_div, ← pow_succ]; exact div_le_div_of_nonneg_left q0.le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    have hWq : W.s ≤ Q₀.s := by rw [hWs]; exact div_le_self q0.le (one_le_pow₀ (by norm_num))
    have e0 : 0 < Q₀.s / 2 ^ e := by positivity
    have w0 : 0 < W.s := by linarith
    have hs' : 2 * (S.P.B : ℝ) ≤ W.s := by linarith
    have hbg := big_of hS.d1 (by linarith) (by linarith) n.near
    have hYi := Ys_nn hY i
    have a1 : (1 + 24 * Ys Y i) / (W.s / 2) ^ 2 ≤ An := by
      refine le_trans ?_ hAn
      have := Ys_mono hY (show i ≤ e by omega)
      exact div_le_div₀ (by linarith) (by linarith) (by positivity) (pow_le_pow_left₀ e0.le hWe 2)
    have hWq2 : K1 * W.s ^ 2 ≤ K1 * Q₀.s ^ 2 := by gcongr
    have hsum := rs_ch (e := e) (i := i) (I := I) (em := em) hbg hBp hs' hg
    have ie : (i : ℝ) ≤ e := by exact_mod_cast (show i ≤ e by omega)
    have st := step hS hE hKO hfit hnum n (by omega) hs' hfit0 a1 hYi (a1.trans hsm) hδ0 hδ (by
        refine le_trans ?_ hcap
        have : (i : ℝ) * (K1 * Q₀.s ^ 2) ≤ e * (K1 * Q₀.s ^ 2) := by gcongr
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h5 : (e + 1 : ℝ) * (K1 * Q₀.s ^ 2) = e * (K1 * Q₀.s ^ 2) + K1 * Q₀.s ^ 2 := by ring
        rw [h5]; linarith) he
      (fun v => S.P.p * (ch W v).vol - (8 ^ k * (A0 + Λ) - Λ) - b * RS S.P.B e (i + 1) g (ch W v) (IF v ∩ I) (fun T => em (emb v T))) fun v r' u' nn => by
        have nn : Nd Pal S.P c Q₀ l₀ G δ (Ys Y (i + 1)) An (M + ((i + 1 : ℕ) : ℝ) * (K1 * Q₀.s ^ 2)) e (i + 1) (ch W v) r' (IF v ∩ I) u' (fun T => em (emb v T)) := nn.mono (by push_cast; linarith)
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · obtain rfl : i + 1 = e := by omega
          have := hleaf _ _ _ _ _ nn
          simpa using this
        · exact ih (i + 1) (by omega) hk _ _ _ _ _ .open_ nn trivial
    refine le_trans ?_ st
    rw [EReal.coe_le_coe_iff]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, vol_sum hbg, Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hsum hb
    have h2 : 288 * W.s ^ 2 + K1 * W.s ^ 2 * lg ≤ Λ := by rw [hΛ]; gcongr
    push_cast; rw [pow_succ]; linarith
end FH.QG.SH
#print axioms FH.QG.SH.grid

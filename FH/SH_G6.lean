/-
FH.SH_G6: **the grid of Theorem D.17 for a prescribed field, with gluing** (`gridV`): as `FH.QG.SH.grid`; the cell `κ` of level `e` may cost `F κ`, and `cs_all`: the total cost is the sum of `F` over the `8^e` cubes. No axioms, no `sorry`.
-/
import FH.SH_G5
import FH.SH_Iter
import FH.DX_Grid17
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QG.SH
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
/-- cost of the cells below the box `κ` -/
def cs (F : K3 → ℝ) : ℕ → K3 → ℝ | 0, κ => F κ | m + 1, κ => ∑ v, cs F m (ck κ v)
theorem two (h : ℕ → ℝ) : ∀ n, ∑ x ∈ Finset.range (2 * n), h x = ∑ x ∈ Finset.range n, ∑ v : Fin 2, h (2 * x + v)
  | 0 => rfl
  | n + 1 => by rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, two h n, Finset.sum_range_succ, Fin.sum_univ_two]; simp [add_assoc]
theorem cubes_succ (h : K3 → ℝ) (i : ℕ) : ∑ k ∈ FH.cubes (i + 1), h k = ∑ k ∈ FH.cubes i, ∑ v, h (ck k v) := by
  unfold FH.cubes
  simp only [Finset.sum_product, Fintype.sum_prod_type]
  rw [pow_succ', two]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e1 : ∀ v : Fin 2, ∑ y ∈ Finset.range (2 * 2 ^ i), ∑ z ∈ Finset.range (2 * 2 ^ i), h (2 * x + v, y, z) = ∑ y ∈ Finset.range (2 ^ i), ∑ z ∈ Finset.range (2 ^ i), ∑ v2 : Fin 2, ∑ v3 : Fin 2, h (2 * x + v, 2 * y + v2, 2 * z + v3) := fun v => by
    rw [two]; refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_congr rfl fun v2 _ => two _ _, Finset.sum_comm]
  rw [Finset.sum_congr rfl fun v _ => e1 v, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm]; rfl
theorem cs_sum (F : K3 → ℝ) : ∀ m i, ∑ k ∈ FH.cubes i, cs F m k = ∑ k ∈ FH.cubes (i + m), F k
  | 0, i => rfl
  | m + 1, i => by rw [show i + (m + 1) = i + 1 + m by ring, ← cs_sum F m (i + 1), cubes_succ]; rfl
theorem cs_all (F : K3 → ℝ) (e : ℕ) : cs F e (0, 0, 0) = ∑ k ∈ FH.cubes e, F k := by
  have := cs_sum F e 0
  rw [zero_add] at this; rw [← this]; simp [FH.cubes]
variable {Pal : Palette} {P₀ : Params} {c : DConst} {Q₀ : Box} {l₀ : Record} {G : Finset ℝ} {δ a An : ℝ} {gg : K3 → Face → ℝ} {e i : ℕ} {W : Box} {r : Record} {I : Finset Face} {u : Face → ℝ} {em : Tile → Tile}
set_option maxHeartbeats 1000000 in
/-- **the grid** for a prescribed field; the leaf at `κ` costs `F κ` -/
theorem gridV {S : State} (hS : MOk P₀ c S) (hE : Supp S.Φ) (hKO : KOk S.P c c.k₀) (hfit : Pal.Fits S.P.B) (hnum : 2 * (S.P.B ^ 2 + 16) ≤ Pal.N) (hgn : NbF gg e) (hgb : ∀ k, In e k → ∑ f, gg k f = 0) (hag : ∀ k f, |a * gg k f| ≤ 1 / 128) {F : K3 → ℝ} {Y M b : ℝ} {g : Tile → ℝ}
    (hs : 2 * (S.P.B : ℝ) ≤ Q₀.s / 2 ^ e) (hfit0 : Pal.lo Pal.N ≤ Q₀.len / 2 ^ lastLevel S.P.B Q₀.s) (hY : 0 ≤ Y) (hAn : (1 + 24 * Ys Y e) / (Q₀.s / 2 ^ e) ^ 2 ≤ An) (hsm : An ≤ 1 / 128)
    (hδ0 : 0 < δ) (hδ : δ ≤ Pal.gap) (hcap : 4 * δ * ((G.card : ℝ) + M + (e + 1) * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2) + 1) ≤ Pal.len) (hb : 0 ≤ b) (hg : ∀ T, 0 ≤ g T)
    (hleaf : ∀ κ W r I u em, NdV Pal S.P c Q₀ l₀ G δ a gg (Ys Y e) An (M + e * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2)) e e κ W r I u em → lower (S.P.p * W.vol - F κ - b * RS S.P.B e e g W I em) (Zfree S 0 .open_ W r)) :
    ∀ k i, i + k = e → 0 < k → ∀ κ W r I u em (ext : Ext), NdV Pal S.P c Q₀ l₀ G δ a gg (Ys Y i) An (M + i * (8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2)) e i κ W r I u em → ext.ok W r →
      lower (S.P.p * W.vol - (cs F k κ + 8 ^ k * ((288 * Q₀.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log δ|))) - (288 * Q₀.s ^ 2 + 8 * ((S.P.B : ℝ) ^ 2 + 8) * Q₀.s ^ 2 * (|Real.log (S.P.τ / 2)| + |Real.log δ|))) - b * RS S.P.B e i g W I em) (Zfree S 0 ext W r) := by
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
    intro i hik _ κ W r I u em ext n he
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
    have st := stepV hS hE hKO hfit hnum hgn hgb hag n (by omega) hs' hfit0 a1 hYi (a1.trans hsm) hδ0 hδ (by
        refine le_trans ?_ hcap
        have : (i : ℝ) * (K1 * Q₀.s ^ 2) ≤ e * (K1 * Q₀.s ^ 2) := by gcongr
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h5 : (e + 1 : ℝ) * (K1 * Q₀.s ^ 2) = e * (K1 * Q₀.s ^ 2) + K1 * Q₀.s ^ 2 := by ring
        rw [h5]; linarith) he
      (fun v => S.P.p * (ch W v).vol - (cs F k (ck κ v) + 8 ^ k * Λ - Λ) - b * RS S.P.B e (i + 1) g (ch W v) (IF v ∩ I) (fun T => em (emb v T))) fun v r' u' nn => by
        have nn : NdV Pal S.P c Q₀ l₀ G δ a gg (Ys Y (i + 1)) An (M + ((i + 1 : ℕ) : ℝ) * (K1 * Q₀.s ^ 2)) e (i + 1) (ck κ v) (ch W v) r' (IF v ∩ I) u' (fun T => em (emb v T)) := nn.mono (by push_cast; linarith)
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · obtain rfl : i + 1 = e := by omega
          have := hleaf _ _ _ _ _ _ nn
          simpa [cs] using this
        · exact ih (i + 1) (by omega) hk _ _ _ _ _ _ .open_ nn trivial
    refine le_trans ?_ st
    rw [EReal.coe_le_coe_iff]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, vol_sum hbg, Finset.sum_const, Finset.card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hsum hb
    have h2 : 288 * W.s ^ 2 + K1 * W.s ^ 2 * lg ≤ Λ := by rw [hΛ]; gcongr
    have h3 : cs F (k + 1) κ = ∑ v, cs F k (ck κ v) := rfl
    push_cast; rw [pow_succ, h3]; linarith
end FH.QG.SH
#print axioms FH.QG.SH.gridV

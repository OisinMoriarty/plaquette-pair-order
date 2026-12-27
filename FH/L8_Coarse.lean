/-
D.7(2) from the elementary near-cubes alone. The latter have half-open nominal size range [B,2B), and the same finite palette is used at every step.
-/
import FH.L8_Final
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.L8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 750000
variable {Pal : Palette} {P : Params} {c : DConst} {Q : Box} {lam : Record} {J : ℕ} {D : PD} {s : D.K → ℝ} {a : Face → ℝ}

def Elementary (P₀ : Params) (c : DConst) (Pal : Palette) : Prop :=
  ∀ k, KOk P₀ c k → ∃ C : ℝ, ∀ (S : State), SOk P₀ (c.kk k) S →
    ∀ (Q : Box) (lam : Record) (a : Face → ℝ) (ext : Ext), Near (c.kk k) Q →
    ext.ok Q lam → Regular Pal S.P Q lam a → (∀ g, |a g| ≤ 1 / 512) →
    (S.P.B : ℝ) ≤ Q.s → Q.s < 2 * S.P.B → lower (-C) (Zfree S 0 ext Q lam)

theorem coarse {P₀ : Params} (hfit : Pal.Fits P₀.B)
    (hnum : 2 * (P₀.B ^ 2 + 16) ≤ Pal.N) (hstar : c.hstar ≤ 1 / 1024)
    (elem : Elementary P₀ c Pal) : D7c P₀ c Pal := by
  intro k hk
  obtain ⟨C,cell⟩ := elem k hk
  refine ⟨|C| + (cost P₀ Pal + 1), fun S hs Q lam a A ext hn he reg ha hB hA => ?_⟩
  have b8 := B8 hs.d1
  have bp : 0 < S.P.B := by
    have : (0:ℝ) < S.P.B := by linarith
    exact_mod_cast this
  let j := lastLevel S.P.B Q.s
  have w1 : (S.P.B : ℝ) ≤ Q.s / 2 ^ j := (lastLevel_spec S.P.B Q.s bp hB).1
  have w2 : Q.s / 2 ^ j < 2 * S.P.B := (lastLevel_spec S.P.B Q.s bp hB).2
  have h : ∀ g, |a g| ≤ A + 300 / Q.s ^ 2 := fun g =>
    (ha g).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨W,r,u,vol,ok,low⟩ := iterate hs.toMOk hfit hnum hn he reg h (by linarith) j w1
  have sm : A + 300 / (Q.s / 2 ^ j) ^ 2 ≤ 1 / 512 := by
    have w8 := b8.trans w1
    have p : 0 < Q.s / 2 ^ j := by linarith
    have y : 300 / (Q.s / 2 ^ j) ^ 2 ≤ 1 / 1024 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  refine le_trans ?_ (low (fun _ => -C) (fun i e h => cell S hs (W i) (r i) (u i) e (ok i).1 h
    (ok i).2.2.2 (fun g => ((ok i).2.2.1 g).trans sm) ((ok i).2.1.symm ▸ w1) ((ok i).2.1.symm ▸ w2)))
  rw [EReal.coe_le_coe_iff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  have le : (2:ℝ) ^ j ≤ Q.s := by
    have p : (1:ℝ) ≤ Q.s / 2 ^ j := by linarith
    simpa using (le_div_iff₀ (by positivity)).mp p
  have cub : (8:ℝ) ^ j ≤ Q.s ^ 3 := by
    rw [show (8:ℝ) = 2 ^ 3 by norm_num, ← pow_mul, mul_comm 3 j, pow_mul]
    exact pow_le_pow_left₀ (by positivity) le 3
  have ca := mul_le_mul_of_nonneg_left cub (abs_nonneg C)
  have cb := mul_le_mul_of_nonneg_right (le_abs_self C) (show (0:ℝ) ≤ 8 ^ j by positivity)
  have x := mul_le_mul_of_nonneg_left ((sub_le_self _ (by norm_num : (0:ℝ) ≤ 1)).trans le)
    (show 0 ≤ (cost P₀ Pal + 1) * Q.s ^ 2 from mul_nonneg (by linarith [cost_nonneg P₀ Pal]) (sq_nonneg _))
  linarith

end FH.L8
#print axioms FH.L8.coarse

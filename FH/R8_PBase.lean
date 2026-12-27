/-
FH.R8_PBase. Finite upper and lower bounds on each open cube, and the
subadditivity estimate with its seam and boundary costs kept explicit.
-/
import FH.KQ_Mono
import FH.KQ_R13
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR

variable {S : State} {str cμ : ℝ} {Φ : MPot}
local notation "er" => ENNReal.ofReal

lemma empty_occ (Q : Box) : occupation Q (fun _ => Letter.e) [] = 0 := by
  simp [occupation, count, wordAt, chron, run, Letter.n]

lemma empty_kernel (P : Params) (Q : Box) (f : History → ℝ) :
    er (Real.exp (f ⟨fun _ => Letter.e, []⟩)) ≤
      kernel P 0 0 f Q (fun _ => Letter.e) (fun _ => Letter.e) [] := by
  unfold kernel
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum (Fin.elim0 : Fin 0 → FreeEvent))
  have hs : simplex Q 0 = Set.univ := by ext ts; simp [simplex, StrictMono]
  have hw : ∀ ts : Fin 0 → ℝ, weight P 0 0 f Q (fun _ => Letter.e) (fun _ => Letter.e) [] ts (fun i => i.elim0)
      = er (Real.exp (f ⟨fun _ => Letter.e, []⟩)) := by
    intro ts
    simp [weight, allActs, chron, run, empty_occ]
  rw [hs, Measure.restrict_univ]
  simp only [hw, lintegral_const]
  simp [volume_pi]

lemma open_nontrivial (hp : KQ.Sup S Φ) {Q : Box} (hl : 1 ≤ Q.len) (str : ℝ) :
    ((-3 * S.P.ε₀ * Q.vol : ℝ) : EReal) ≤ openSup S str Q 0 := by
  let lam : Record := ⟨fun _ => Letter.e, fun _ => Letter.e, []⟩
  have he : Unrestricted str Q lam := by simp [Unrestricted, lam]
  unfold openSup
  refine le_trans ?_ (le_iSup₂_of_le lam he le_rfl)
  apply KQ.low_iff.2
  refine le_trans ?_ (empty_kernel S.P Q (PhiOn S.Φ Q .open_))
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.2
  have h := FH.U.phi_boundF (Φ := Φ)
    ⟨FH.T.potOk_iff.1 hp.2.toPotOkM, hp.2.empty, hp.2.conn⟩
    (FH.HX.Cu.ce_nn hp.2) hl .open_ [] ⟨fun _ => Letter.e, []⟩
  rw [hp.1]
  change _ ≤ PhiOnM Φ Q .open_ [] ⟨fun _ => Letter.e, []⟩
  linarith [(abs_le.1 h).1]

/-- Real pressure in a finite cube. -/
def rate (S : State) (str : ℝ) (m : ℕ) : ℝ :=
  (openSup S str (cubeBox m) 0).toReal / (cubeBox m).vol

lemma cube_pos (m : ℕ) : 0 < (cubeBox m).vol := by
  unfold Box.vol cubeBox b₀
  have : 0 < max m 1 := by omega
  positivity

lemma cube_long (m : ℕ) : 1 ≤ (cubeBox m).len := by
  change 1 ≤ (b₀ : ℝ) * max m 1
  exact one_le_mul_of_one_le_of_one_le (by norm_num [b₀]) (by exact_mod_cast le_max_right m 1)

/-- Hypotheses for the fixed-state thermodynamic limit. -/
structure Fixed (S : State) (str cμ : ℝ) (Φ : MPot) : Prop where
  sup : KQ.Sup S Φ
  mu : |S.P.μ| ≤ cμ * S.P.ε₀
  nu : |S.P.ν| ≤ 6
  strip : 0 ≤ str

theorem Fixed.rate_eq (h : Fixed S str cμ Φ) (m : ℕ) :
    ((rate S str m * (cubeBox m).vol : ℝ) : EReal) = openSup S str (cubeBox m) 0 := by
  have hi : openSup S str (cubeBox m) 0 ≤ ((KQ.Kb S.P.τ cμ * (cubeBox m).vol : ℝ) : EReal) := by
    unfold openSup
    refine iSup₂_le fun lam _ => K.up_iff.2 ?_
    exact KQ.crude h.sup h.mu h.nu (by simp [n3]) (cube_long m) lam
  have lo := open_nontrivial h.sup (cube_long m) str
  unfold rate
  rw [div_mul_cancel₀ _ (cube_pos m).ne']
  exact EReal.coe_toReal (ne_top_of_le_ne_top (EReal.coe_ne_top _) hi)
    (ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) lo)

theorem Fixed.rate_low (h : Fixed S str cμ Φ) (m : ℕ) : -3 * S.P.ε₀ ≤ rate S str m := by
  have lo := open_nontrivial h.sup (cube_long m) str
  rw [← h.rate_eq m, EReal.coe_le_coe_iff] at lo
  exact le_of_mul_le_mul_right lo (cube_pos m)

theorem Fixed.pot (h : Fixed S str cμ Φ) : PotOk S.P S.Φ := by
  rw [h.sup.1]
  exact potOk_of_M (FH.T.potOk_iff.1 h.sup.2.toPotOkM)

theorem Fixed.divide (h : Fixed S str cμ Φ) {m n k r : ℕ}
    (hn : n = k * m + r) (hk : 1 ≤ k) (hm : 1 ≤ m) :
    rate S str n * ((b₀ : ℝ) * n) ^ 3 ≤ rate S str m * ((b₀ : ℝ) * n) ^ 3 +
      ((16 + 2112 * S.P.τ) * (3 * ((k : ℝ) + 1)) +
       (KQ.Kb S.P.τ cμ + |rate S str m|) * (3 * ((b₀ : ℝ) * r))) *
        ((b₀ : ℝ) * n) ^ 2 := by
  have n1 : 1 ≤ n := by rw [hn]; have := Nat.mul_le_mul hk hm; omega
  have H := KQ.cube_div h.sup h.mu h.nu (b := 0) (by simp [n3]) h.strip hn hk hm
    (p := rate S str m) (A := 0) (fun B hB => KQ.cube_tr h.pot hm hB (by
      rw [← h.rate_eq m, KQ.cb_vol hm, zero_mul, add_zero]))
  rw [← h.rate_eq n, KQ.cb_vol n1, EReal.coe_le_coe_iff, abs_zero, add_zero,
      zero_mul, add_zero] at H
  exact H

end FH.R8
#print axioms FH.R8.Fixed.divide
#print axioms FH.R8.Fixed.rate_low

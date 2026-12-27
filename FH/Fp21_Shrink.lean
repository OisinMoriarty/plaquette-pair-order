/-
FH.Fp21_Shrink. The scale-free vanishing witness cost used by F.17(c).
-/
import FH.Fp21_Short
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Fp21
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.BR FH.HX.Cu FH.RiskF FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {X : FHG.Fix3} {Y : Fixd} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b z : Fin 3 → ℝ} {i j : ℕ}
variable {D d : ℝ} {R A : Box} {W : Wit}
variable {P : Params} {a t r ε η e ρ κ v L M : ℝ} {ph : Phase}
variable {cs : ℕ → Case} {q : (Fin 3 → ℝ) → ℝ} {cq Cq : ℝ}

open FH.U

structure Trial (rk : RankRule) (c : Case) (W : Wit) : Prop where
  ok : WitOk rk W c 1
  tilt : B10 c.P c.D c.H W.b
  zero : W.B = 0
  no : W.adm = false
  all : ∀ fl,W.ev fl = 1

theorem tiny_A (hX : FixOk Y) (hs : SameP Y.P₀ c.P) (h : Trial rk c W)
    (h1 : 1 ≤ c.D) :
    W.A c 0 ≤ (c.D^(-(2 * Y.P₀.δ)) + c.D^(-(1-2*Y.P₀.γ-Y.P₀.σ))) * c.T := by
  have h0 : 0 < c.D := by linarith
  have hB : n3 W.b ≤ c.D ^ (-Y.P₀.δ) * c.a := by
    rw [←same_δ hs]; exact h.tilt.trans (min_le_right _ _)
  have ht := (TT_mono_top c.P (by rw [hs.2.2.2.2.2.1]; exact hX.g12.1) c.H h0)
  have ht' := ht.1
  rw [ht.2, hs.2.1] at ht'
  unfold Wit.A
  rw [h.zero,max_self,zero_add,add_zero,hs.2.2.1,add_mul]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2)
      (pow_nonneg h0.le 3)).trans ?_
    rw [mul_pow, ← Real.rpow_natCast (c.D ^ (-Y.P₀.δ)) 2, ← Real.rpow_mul h0.le]
    unfold Case.T TT Case.a
    rw [show -Y.P₀.δ * ((2 : ℕ) : ℝ) = -(2 * Y.P₀.δ) by push_cast; ring]
    exact le_of_eq (by ring)
  · calc _ = c.D^(-(1-2*Y.P₀.γ-Y.P₀.σ)) * c.D^(3-2*Y.P₀.γ) := by
            rw [← Real.rpow_add h0];congr 1;ring
         _ ≤ _ := by gcongr; exact ht'

theorem shrink (hX : FixOk Y) (hc : FH.U.Sq rk Y cs) (hd : ∀ n,1 ≤ (cs n).D)
    {ws : ℕ → Wit} (hw : ∀ n, Trial rk (cs n) (ws n)) :
    (∀ n, (ws n).A (cs n) 0 ≤ 2 * (cs n).T) ∧
    Tendsto (fun n => (ws n).A (cs n) 0 / (cs n).T) atTop (𝓝 0) := by
  have g := hX.g11
  have hδ : 0 < Y.P₀.δ := by unfold Params.δ; linarith [g.1]
  have hσ : 0 < 1-2*Y.P₀.γ-Y.P₀.σ := by linarith [g.1,g.2.1]
  have v := fun n => tiny_A hX (hc.pri n).same (hw n) (hd n)
  have h0 (n) : 0 < (cs n).D := by linarith [hd n]
  have hp (n) : 0 < (cs n).T := by
    have := amp_pos (cs n).P (cs n).H (h0 n)
    have := h0 n
    unfold Case.T TT;positivity
  constructor
  · intro n
    refine (v n).trans (mul_le_mul_of_nonneg_right ?_ (hp n).le)
    linarith [Real.rpow_le_one_of_one_le_of_nonpos (hd n) (by linarith : -(2*Y.P₀.δ) ≤ 0),
      Real.rpow_le_one_of_one_le_of_nonpos (hd n) (neg_nonpos.mpr hσ.le)]
  · have hu : Tendsto (fun n => (cs n).D^(-(2*Y.P₀.δ)) +
        (cs n).D^(-(1-2*Y.P₀.γ-Y.P₀.σ))) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop (show 0 < 2*Y.P₀.δ by linarith)).comp hc.top).add
        ((tendsto_rpow_neg_atTop hσ).comp hc.top)
    refine squeeze_zero (fun n => div_nonneg ?_ (hp n).le)
      (fun n => (div_le_iff₀ (hp n)).2 (v n)) hu
    have := h0 n
    unfold Wit.A
    rw [(hw n).zero]
    positivity

#print axioms shrink
end FH.Fp21

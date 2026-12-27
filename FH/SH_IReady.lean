/-
  A shifted marked moment bound along every allowed witness sequence. The price-window constants are independent of the sequence.
-/
import FH.SH_IPositive
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Gauge
open FH
local notation "er" => ENNReal.ofReal

open FH.T FH.F8
variable {X : FHG.Fix3} {Cs ps : ℝ} {rk : RankRule} {c : Case} {w : Wit}
variable {Q : Box} {P : Params} {G : Graph} {lam : Record} {F : Flag}
variable {H Ha H' : ℝ≥0∞} {g g' γ β d s u B C Cb : ℝ}
variable {x : Fin 3 → ℝ} {Φ : MPot} {E : ExtM} {Fl : List Flag}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {fl : FreeList}
variable {md : Mode} {q L Df0 CA : ℝ} {ℓ : ℝ≥0∞}
variable {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}

theorem threshold (hx : X.Ok) (hq : 0 < q) :
    ∀ᶠ D : ℝ in atTop, ∀ P : Params, SameP X.X.P₀ P → ∀ H,
      er (D^(P.γ/P.p₁)) ≤ er (q*amp P H D*D) := by
  let P₀ := X.X.P₀
  have hu : P₀.γ/P₀.p₁ < 1-P₀.γ := (div_lt_iff₀ hx.x.g12.1).mpr (by
    rw [mul_comm];exact hx.x.g3)
  let ε := 1-P₀.γ-P₀.γ/P₀.p₁
  have he : 0 < ε := sub_pos.mpr hu
  filter_upwards [(tendsto_rpow_neg_atTop he).eventually (gt_mem_nhds hq),
      eventually_gt_atTop 0] with D h hD
  intro P hs H
  have h₁ : D^(-ε) * D^(-P₀.γ) * D = D^(P₀.γ/P₀.p₁) := by
    rw [←Real.rpow_add hD,←Real.rpow_add_one hD.ne']
    unfold ε
    congr 1
    ring
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (show D^(-P.γ) ≤ amp P H D from le_max_left _ _) hq.le) hD.le))
  rw [hs.2.1,hs.2.2.2.2.2.1,←h₁]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.le (by positivity)) hD.le

theorem ready : Ready rk X Cs ps := by
  intro Df0 Cb CA q ℓ md cs ws gg hx _ hq h
  have ht := h.sq.old.top
  filter_upwards [ht.eventually (threshold hx hq),ht.eventually_ge_atTop 2] with n hn hd
  by_cases hm : md = .pos
  · subst md
    obtain ⟨ha,hf,hl,he⟩ := h.gauge.2 n
    have hp := h.sq.old.pri n
    have hd₀ : 0 < (cs n).D := by linarith
    have ha₀ : 0 < (cs n).a :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos hd₀ _) (le_max_left _ _)
    rw [eta,if_pos rfl,he]
    exact positive hx hp (h.ok n) ha hf hl (h.sq.old.rate n).2 (by linarith)
      (by positivity) (hn _ hp.same _)
  · exact cheap hx h hm hd

#print axioms ready
#print axioms Offer.floor
#print axioms Offer.expect
end FH.QG.SH.Gauge

/-
  The empty insertion recovers an exponential pin estimate. Infinite active price forces a pin-free live history.
-/
import FH.SH_KQuotes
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
open FH.QG.SH.MF FH.QG.SH.MF.Tr
variable {α ε A M R r σ : ℝ} {ι : Type} {S : Finset Pos}

def pinPrice (α B : ℝ) := fixedA α+fixedB B+1
theorem pinPrice_one (hα : 0 < α) (hb : 0 < B) : 1 ≤ pinPrice α B := by
  unfold pinPrice;linarith [fixedA_le hα,fixedB_le hb]

namespace Market
variable (h : Market rk c w β γ α B C)
include h

theorem empty :
    h.sample.mean.E (fun fl => er (Real.exp (β * (w.h fl).M))) ≤
      er (Real.exp ((fixedA α+fixedB B)*w.A c γ)) := by
  have hd := h.large
  obtain ⟨u,hl,hf⟩ := width (show 256 ≤ c.D/2 by linarith) (s:=c.D)
    (by linarith) (by linarith) h.sigma h.upper
  let t : Boxes ℕ := ⟨∅,fun _ => w.Q,fun _ => 0,w.b,by simp,h.small.trans (by norm_num),by simp⟩
  have h₀ := h.both t rfl hf hl
  simp only [Boxes.reads,Boxes.bulk,Boxes.area,t,Finset.sum_empty,Real.exp_zero,ENNReal.ofReal_one,
    mul_one,mul_zero,add_zero] at h₀
  refine h₀.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  have h₁ : 0 < c.D := by linarith
  have h₂ : c.D^3 * c.D ^ (c.P.σ-1) = c.D^(2+c.P.σ) := by
    rw [← Real.rpow_natCast,←Real.rpow_add h₁]
    congr 1;push_cast;ring
  unfold Patch.rate
  rw [add_mul,mul_assoc,h₂]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h.surface (by linarith [fixedB_le h.skin]))

theorem pins :
    Paid h.sample.mean (fun fl => β * (w.h fl).M) (pinPrice α B * w.A c γ) := by
  have ha : 0 ≤ w.A c γ := zero_le_one.trans h.one
  have hb : 0 ≤ pinPrice α B := zero_le_one.trans (pinPrice_one h.quad h.skin)
  let t := (fixedA α+fixedB B)*w.A c γ
  have ht : 0 ≤ t := mul_nonneg (by linarith [fixedA_le h.quad,fixedB_le h.skin]) ha
  refine Paid.of_meas (fun n ev => by
    change Measurable (fun _ : Fin n → ℝ => β * ((w.h ⟨n,fun _ => 0,ev⟩).M:ℝ))
    exact measurable_const) (mul_nonneg hb ha) ?_
  have p := h.sample.mean.mono (fun fl _ => FM8.tangency (β * (w.h fl).M) t)
  unfold BP.E at p
  rw [h.sample.mean.add (fun _ _ => measurable_const), h.sample.mean.const,h.sample.mean.smul] at p
  refine (p.trans (add_le_add le_rfl (mul_le_mul_left' h.empty _))).trans ?_
  change er t + er (Real.exp (-t))*er (Real.exp t) ≤ _
  rw [expo,neg_add_cancel,Real.exp_zero,← ENNReal.ofReal_add ht zero_le_one]
  unfold pinPrice
  rw [add_mul,one_mul]
  exact ENNReal.ofReal_le_ofReal (add_le_add le_rfl h.one)

theorem no_pins (hr : B9 c.P c.D c.H c.Hact) (ht : c.H = ⊤) (hl : h.sample.mean.live fl) :
    (w.h fl).M = 0 := by
  have ha := lower_top (by linarith [h.large]) (show 0 < c.P.δ by unfold Params.δ;linarith [h.sigma]) hr ht
  have hv : value c w c.g fl ≠ 0 := left_ne_zero_of_mul (right_ne_zero_of_mul hl.2)
  rw [show c.g = 0 by simp [Case.g,gOf,ha]] at hv
  exact inactive hv

end Market

#print axioms Market.pins
#print axioms Market.no_pins
end FH.QG.SH.Gauge

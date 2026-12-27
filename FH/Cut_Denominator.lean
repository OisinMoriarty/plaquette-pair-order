/-
Weighted unmarked denominator. A common exterior constant C is kept explicit.
The reverse implication uses realization of e, in contrast to the marked bound.
-/
import FH.Cut_Inverse
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)
variable {U : List Timed} {f : FHG.FreeList → ℝ≥0∞} {φ : History → ℝ} {H : Hs d → ℝ≥0∞}
open FH.HX.Sh

open FH.R6.CN (Realized)
variable {C : ℝ}

def bill (P : Params) (g : ℝ) (Q : Box) (lam : Record) (C : ℝ) (φ : History → ℝ)
    (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev0 Q) : ℝ≥0∞ :=
  er (Real.exp C) * weight P g 0 φ Q lam.wlo lam.whi lam.timed ts (fun i => (ev i).1)

theorem bill_eq (P : Params) (g : ℝ) (Q : Box) (lam : Record) (C : ℝ) (φ : History → ℝ) :
    er (Real.exp C) * FHG.kernelF P g 0 φ Q lam.wlo lam.whi lam.timed (fun _ => 1) =
      ∑' n : ℕ, ∑' ev : Fin n → Ev0 Q, ∫⁻ ts in simplex Q n, bill P g Q lam C φ n ts ev := by
  unfold FHG.kernelF
  simp only [mul_one,← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  let F := fun ev : Fin n → FreeEvent =>
    ∫⁻ ts in simplex Q n, er (Real.exp C) * weight P g 0 φ Q lam.wlo lam.whi lam.timed ts ev
  let S : Set (Fin n → FreeEvent) := {ev | ∀ i, (ev i).ok Q.sites}
  have h : (∑' ev : Fin n → Ev0 Q, ∫⁻ ts in simplex Q n, bill P g Q lam C φ n ts ev) =
      ∑' ev : S, F ev.1 := (okEquiv Q n).tsum_eq (fun ev => F ev.1)
  rw [h,tsum_subtype S F]
  refine tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  by_cases he : ev ∈ S
  · exact (Set.indicator_of_mem he F).symm
  rw [Set.indicator_of_notMem he]
  have hh : ¬ ∀ i, (ev i).ok Q.sites := he
  simp [weight,hh]

theorem bill_cost (P : Params) (g : ℝ) (Q : Box) (lam : Record) (C : ℝ)
    (φ : History → ℝ) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev0 Q) :
    bill P g Q lam C φ n ts ev = boxWeight P g Q lam n ts ev *
      er (Real.exp (C + φ ⟨lam.wlo,allActs lam.timed ts (fun i => (ev i).1)⟩)) := by
  unfold bill boxWeight weight
  dsimp only
  simp only [Pi.zero_apply,add_zero]
  split_ifs
  · rw [Real.exp_add,er,← ENNReal.ofReal_mul (Real.exp_pos _).le,er,
      ← ENNReal.ofReal_mul' (Real.exp_pos _).le,Real.exp_add]
    congr 1
    simp only [Real.exp_add]
    ring
  · simp

def Denom (V : CbB d J) (e : ExB d J) (H : Hs d → ℝ≥0∞) (C : ℝ)
    (φ : History → ℝ) : Prop :=
  ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) (w : SeamW V.1 J d)
    (σ : Equiv.Perm (Fin n)), ts ∈ Ti V.1 J n → Fresh e ts →
    StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) → Kin V.1 J e.1 e.2.1 (joined V e ev w ts) →
    er (Real.exp (C + φ ⟨(rcB V.1 e).wlo,chron (raw V e ev ts σ)⟩)) ≤ H (joined V e ev w ts)

theorem bill_bound (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    (hd : Denom V e H C φ) (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (ev : Fin n → Ev0 V.1) :
    up (bill P g V.1 (rcB V.1 e) C φ) (ms (liftClock V.1 J ∘ ts) ev) ≤
      ∑' w, weightTor P g V ∅ e H ev w ts := by
  have inj : Function.Injective (liftClock V.1 J ∘ ts) :=
    fun i j he => ht.1.2.injective (clock_inj V.1 (ht.1.1 i) (ht.1.1 j) he)
  obtain ⟨σ,hσ,_⟩ := sort_unique inj
  rw [← ms_equiv σ _ ev,up_eq _ _ hσ,bill_cost,
    show (liftClock V.1 J ∘ ts) ∘ σ = liftClock V.1 J ∘ ts ∘ σ from rfl,weight_by_seam h hr ht hf ev σ,
    ← ENNReal.tsum_mul_right]
  refine ENNReal.tsum_le_tsum fun w => ?_
  unfold torWeight weightTor filled
  change Kf P g V.1 _ e (joined V e ev w ts) * _ ≤ Kf P g V.1 _ e (joined V e ev w ts)
  unfold Kf
  split_ifs with ha
  · rw [mul_one]
    exact mul_le_mul_of_nonneg_left (hd _ _ _ w σ ht hf hσ ha.2) (zero_le _)
  · simp

theorem denom_bound (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    (hH : Measurable H) (hd : Denom V e H C φ) :
    er (Real.exp C) * FHG.kernelF P g 0 φ V.1 (rcB V.1 e).wlo (rcB V.1 e).whi
      (rcB V.1 e).timed (fun _ => 1) ≤
      ∫⁻ ω : HB d J, H ω.1 ∂kerC P g V.1 ∅ e := by
  rw [bill_eq,tor_integral P g V ∅ e h.1 hH]
  refine ENNReal.tsum_le_tsum fun n => rotate_ge (e:=e) (cb_len V)
    (fun n ts ev => ∑' w, weightTor P g V ∅ e H (n:=n) ev w ts)
    (bill P g V.1 (rcB V.1 e) C φ) ?_ ?_ n
  · exact fun n ev => Measurable.ennreal_tsum fun w => weight_meas P g V ∅ e hH ev w
  · exact fun n ts ev ht hf => bill_bound h hr hd ht hf ev

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.denom_bound


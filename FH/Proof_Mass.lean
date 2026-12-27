/-
The exact unmarked equality at zero prefix. All clocks and the spatial labels
are reindexed, and summation over the seam word counts each ordinary filling once.
-/
import FH.Proof_Occupation
import FH.Proof_Ordinary
import FH.Proof_Transfer
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)

open FH.R6.CN (Realized)
open FH.HX.Sh

omit [NeZero J] in
open Classical in
theorem ordinary_weight (P : Params) (g : ℝ) (V : CbB d J) (e : ExB d J)
    (ev : Fin n → Ev0 V.1) (ts : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    boxWeight P g V.1 (rcB V.1 e) n (liftClock V.1 J ∘ ts ∘ σ) (ev ∘ σ) =
      if valid V.1 (rcB V.1 e) (chron (raw V e ev ts σ)) then
        er ((∏ i, amplitude P g (ev i).1) * Real.exp (P.τ * P.μ *
          occupation V.1 (rcB V.1 e).wlo (chron (raw V e ev ts σ))))
      else 0 := by
  have ha : ∀ i, ((ev ∘ σ) i).1.ok V.1.sites := fun i => (ev (σ i)).2
  have hp : (∏ i, amplitude P g ((ev ∘ σ) i).1) = ∏ i, amplitude P g (ev i).1 :=
    Equiv.prod_comp σ (fun i => amplitude P g (ev i).1)
  unfold boxWeight weight
  simp only [ha,implies_true,true_and,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,hp,valid]
  split_ifs <;> first | rfl | contradiction

theorem weight_by_seam (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (ev : Fin n → Ev0 V.1)
    (σ : Equiv.Perm (Fin n)) :
    boxWeight P g V.1 (rcB V.1 e) n (liftClock V.1 J ∘ ts ∘ σ) (ev ∘ σ) =
      ∑' w, torWeight P g V e ev w ts := by
  classical
  have eq w := glued_iff h hr ht hf ev w σ
  rw [ordinary_weight,tsum_eq_single (needed V e ev ts σ) (fun w hw => ?_)]
  · have hc := joined_can h.1 ht hf ev (needed V e ev ts σ)
    unfold torWeight Kf
    by_cases hv : valid V.1 (rcB V.1 e) (chron (raw V e ev ts σ))
    · have hK := (eq _).mpr ⟨hv,rfl⟩
      rw [if_pos hv,if_pos ⟨hc,hK⟩,mul_one,occupation_eq h hr ht hf hK σ]
      unfold Din
      rw [joined_amp P g h.1 ht ev (needed V e ev ts σ)]
    · rw [if_neg hv,if_neg (fun H => hv ((eq _).mp H.2).1)]
  · exact if_neg (fun H => hw ((eq _).mp H.2).2)

theorem weight_eq (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (ev : Fin n → Ev0 V.1) :
    up (boxWeight P g V.1 (rcB V.1 e)) (ms (liftClock V.1 J ∘ ts) ev) =
      ∑' w, torWeight P g V e ev w ts := by
  have inj : Function.Injective (liftClock V.1 J ∘ ts) :=
    fun i j he => ht.1.2.injective (clock_inj V.1 (ht.1.1 i) (ht.1.1 j) he)
  obtain ⟨σ,hσ,_⟩ := sort_unique inj
  rw [← ms_equiv σ _ ev,up_eq _ _ hσ]
  exact weight_by_seam h hr ht hf ev σ

theorem unmarked_mass (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e) :
    Zcirc P g 0 0 V.1 (rcB V.1 e) = kerC P g V.1 ∅ e Set.univ := by
  rw [box_torus P g V.1 (rcB V.1 e) (cb_len V),tor_mass P g V e h.1]
  refine tsum_congr fun n => tsum_congr fun ev => lintegral_congr_ae ?_
  filter_upwards [ae_restrict_mem (Ti_meas V.1 n),ae_restrict_of_ae (fresh_ae e n)] with ts ht hf
  exact weight_eq h hr ht hf ev

theorem unmarked_Zo (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e) (ext : FHG.ExtM) :
    FHG.Zo P g 0 0 ext V.1 (rcB V.1 e) = kerC P g V.1 ∅ e Set.univ :=
  (zo_zero P g V.1 (rcB V.1 e) ext).trans (unmarked_mass h hr)

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.weight_eq
#print axioms FH.RiskH.Bridge.unmarked_mass
#print axioms FH.RiskH.Bridge.unmarked_Zo

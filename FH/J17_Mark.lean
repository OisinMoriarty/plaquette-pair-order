/- Sum over marked subhistories in the free ensemble. -/
import FH.J17_Coupon
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J17
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

def bill (m : ℕ) (r : ℝ) (W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞) :=
  ∑' n, er (r^n) * ∑' ev, FH.HX.Sh.ind (Legal (FHG.tbox m m) ev) *
    ∫⁻ ts in Sx 0 m n, W n ts ev

lemma label_cost (pf : FHGR.U.PotOkM P.ε₀ Φ) (hm : 0 < m)
    (k : KBound P m Φ U) (hl : Unrestr (FHG.tbox m m) lam)
    (w : ∀ n ev, Measurable fun ts => W n ts ev) (ev : Fin n → FreeEvent) :
    (∫⁻ ts in Sx 0 m n, coupon (FHG.tbox m m) W (ms ts ev) *
      J 0 m (fun M => FH.HX.Sh.up (openW P m Φ lam lam.timed) (ms ts ev + M))) ≤
    er (Real.exp (cost P m U)) * (er ((rate P m)^n) *
      (FH.HX.Sh.ind (Legal (FHG.tbox m m) ev) * ∫⁻ ts in Sx 0 m n, W n ts ev)) := by
  rw [← mul_assoc,← mul_assoc,← lintegral_const_mul _ (w n ev)]
  refine setLIntegral_mono' (Sx_meas _ _ _) fun ts ht => ?_
  rw [coupon,up_eq _ _ ht.1]
  by_cases h : Legal (FHG.tbox m m) ev
  · exact (mul_le_mul_left' (complement pf hm k hl ht (legal_in h hm ht)) _).trans_eq (by ac_rfl)
  · rw [ind_f h]
    simp

lemma pay (pf : FHGR.U.PotOkM P.ε₀ Φ) (hm : 0 < m)
    (k : KBound P m Φ U) (hl : Unrestr (FHG.tbox m m) lam)
    (w : ∀ n ev, Measurable fun ts => W n ts ev) :
    J 0 m (fun M => coupon (FHG.tbox m m) W (takeFlag M) *
      FH.HX.Sh.up (openW P m Φ lam lam.timed) (forget M)) ≤
    er (Real.exp (cost P m U)) * bill m (rate P m) W := by
  rw [flag_eq (coupon_mm _ w) (open_mm pf _ _ _),bill,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (label_cost pf hm k hl w)

theorem mark (sup : FH.KQ.Sup S Φ) (hm : 0 < m)
    (k : KBound S.P m Φ U) (hl : Unrestr (FHG.tbox m m) lam)
    (w : ∀ n ev, Measurable fun ts => W n ts ev)
    (sel : Witness (FHG.tbox m m) f W) :
    hist S 0 (FHG.tbox m m) lam f ≤
      er (Real.exp (cost S.P m U)) * bill m (rate S.P m) W := by
  rw [hist,sup.1,FHG.kernelF]
  simp only [box_sx hm]
  refine le_trans ?_ (pay sup.2 hm k hl w)
  let G := openW S.P m Φ lam lam.timed
  let H := fun n ts ev => G n ts ev * f (lst ts ev)
  refine choose_flag (W := H) (coupon_mm _ w) (open_mm sup.2 _ _ _) ?_
  intro n ts ev hs
  rw [up_eq _ _ hs.1]
  by_cases z : G n ts ev = 0
  · exact ⟨0,zero_le _,by dsimp only [H];rw [z,zero_mul]; exact zero_le _⟩
  obtain ⟨L,s,q⟩ := find sel (srt_ofFn _ hs.1) (legal_iff.mp (support z))
  rw [ms_list]
  exact ⟨L,s,(mul_comm _ _).le.trans (mul_le_mul_right' q _)⟩

end FH.J17
#print axioms FH.J17.mark

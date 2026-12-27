/-
The constants in the two directions of the comparison. This section also
checks realization directly for every contributing marked filling.
-/
import FH.Cut_Denominator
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

theorem realized (P : Params) (hor : Bool) (h : Rok V.1 e) (hG : Interior V.1 G)
    (ht : ts ∈ Ti V.1 J n) (hc : Can J (filled V G e ev w ts))
    (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) : Realized (pmC d J P hor) V e := by
  refine ⟨⟨_,hc⟩,e.2.2.2,ext_eq hc h (fun a ha => ?_) (fun x hx => if_neg hx)
    hk.2.1 (Finset.filter_true_of_mem h.mks)⟩
  rw [filled_mem]
  exact ⟨fun h' => h'.elim (fun h' => h'.elim id (fun hm => absurd (adds_in ht hm) ha))
    (fun hm => absurd (marks_in hG hm) ha),fun hm => .inl (.inl hm)⟩

theorem inactive (hor : Bool) (h : Rok V.1 e) (hG : Interior V.1 G)
    (hr : ¬ Realized (pmC d J P hor) V e) (g : ℝ) :
    kerC P g V.1 G e = 0 := by
  apply Measure.measure_univ_eq_zero.mp
  rw [← lintegral_one,tor_integral P g V G e h (show Measurable (fun _ : Hs d => (1:ℝ≥0∞))
    from measurable_const)]
  refine ENNReal.tsum_eq_zero.mpr fun n => ENNReal.tsum_eq_zero.mpr fun ev => ?_
  refine (lintegral_congr_ae (g:=fun _ => 0) ?_).trans lintegral_zero_fun
  filter_upwards [ae_restrict_mem (Ti_meas V.1 n)] with ts ht
  exact ENNReal.tsum_eq_zero.mpr fun w =>
    if_neg (fun ha => hr (realized P hor h hG ht ha.1 ha.2))

def extend (H : HB d J → ℝ≥0∞) : Hs d → ℝ≥0∞ :=
  Function.extend Subtype.val H 0

omit [NeZero J] in
theorem ext_meas {H : HB d J → ℝ≥0∞} (h : Measurable H) : Measurable (extend H) :=
  FH.PD.val_emb.measurable_extend h measurable_const

omit [NeZero J] in
theorem extend_on (H : HB d J → ℝ≥0∞) (ω : HB d J) : extend H ω.1 = H ω :=
  Subtype.val_injective.extend_apply H 0 ω

theorem scalar (P : Params) (g : ℝ) (Q : Box) (lam : Record)
    (L : List Timed) (φ : History → ℝ) (f : FHG.FreeList → ℝ≥0∞) (C : ℝ) :
    FHG.kernelF P g 0 φ Q lam.wlo lam.whi L (fun a => er (Real.exp C) * f a) =
      er (Real.exp C) * FHG.kernelF P g 0 φ Q lam.wlo lam.whi L f := by
  unfold FHG.kernelF
  simp only [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => tsum_congr fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact lintegral_congr fun ts => mul_left_comm _ _ _

theorem priced (h : adC P g V.1 e) (hg : 0 ≤ g) (hG : Interior V.1 G) (hU : Units V.1 G U)
    {A : HB d J → ℝ≥0∞} (hA : Measurable A)
    (hc : ∀ n (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) w (σ : Equiv.Perm (Fin n)),
      ts ∈ Ti V.1 J n → Fresh e ts → StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) →
      ∀ hC : Can J (filled V G e ev w ts), Kin V.1 J e.1 e.2.1 (filled V G e ev w ts) →
      A ⟨filled V G e ev w ts,hC⟩ ≤
        er (Real.exp (C + φ ⟨(rcB V.1 e).wlo,chron (rawM V e U ev ts σ)⟩)) * f (fl V.1 J ts ev σ)) :
    (∫⁻ ω : HB d J, A ω ∂kerC P g V.1 G e) ≤
    er (Real.exp C) * (er (g ^ srcs G) * FHG.kernelF P g 0 φ V.1
      (rcB V.1 e).wlo (rcB V.1 e).whi ((rcB V.1 e).timed ++ U) f) := by
  have hcmp : Compared V G e U (extend A) φ (fun a => er (Real.exp C) * f a) := by
    intro n ts ev w σ ht hf hs ha hk
    rw [show extend A (filled V G e ev w ts) = _ from extend_on A ⟨_,ha⟩]
    refine (hc n ts ev w σ ht hf hs ha hk).trans_eq ?_
    rw [Real.exp_add,er,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_assoc]
    exact mul_left_comm _ _ _
  have hl := kernel_le h hg hG hU (ext_meas hA) hcmp
  rw [scalar,mul_left_comm (er (g ^ srcs G))] at hl
  simpa only [extend_on] using hl

theorem unpriced (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    {A : HB d J → ℝ≥0∞} (hA : Measurable A)
    (hc : ∀ n (ts : Fin n → ℝ) (ev : Fin n → Ev0 V.1) w (σ : Equiv.Perm (Fin n)),
      ts ∈ Ti V.1 J n → Fresh e ts → StrictMono ((liftClock V.1 J ∘ ts) ∘ σ) →
      ∀ hC : Can J (joined V e ev w ts), Kin V.1 J e.1 e.2.1 (joined V e ev w ts) →
      er (Real.exp (C + φ ⟨(rcB V.1 e).wlo,chron (raw V e ev ts σ)⟩)) ≤ A ⟨_,hC⟩) :
    er (Real.exp C) * FHG.kernelF P g 0 φ V.1 (rcB V.1 e).wlo (rcB V.1 e).whi
      (rcB V.1 e).timed (fun _ => 1) ≤
      ∫⁻ ω : HB d J, A ω ∂kerC P g V.1 ∅ e := by
  have hd : Denom V e (extend A) C φ := by
    intro n ts ev w σ ht hf hs hk
    exact (hc n ts ev w σ ht hf hs (joined_can h.1 ht hf ev w) hk).trans_eq (extend_on _ _).symm
  simpa only [extend_on] using denom_bound h hr (ext_meas hA) hd

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.inactive
#print axioms FH.RiskH.Marked.priced
#print axioms FH.RiskH.Marked.unpriced


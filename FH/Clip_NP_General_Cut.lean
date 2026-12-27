/-
C.1 after removing exterior and history clock ties, with unchanged ρ.
The disintegration identity applies to all integrable observables on the
subtype. Consequently the additional C.5 model assumptions also transfer.
-/
import FH.Clip_NP_General_Mod
import FH.PF_C5
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Part
open FH.RiskH.Part
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

theorem dg {α β : Type} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {κ : β → Measure α} {ρ : Measure β} (a : Dg μ ρ κ) {T : Set α} (m : MeasurableSet T) :
    Dg (μ.comap (Subtype.val : T → α)) ρ (fun e => (κ e).comap Subtype.val) := by
  classical
  have emb := MeasurableEmbedding.subtype_coe m
  have ext : ∀ F : T → ℝ≥0∞, Measurable F →
      ∃ H : α → ℝ≥0∞, Measurable H ∧
        ∀ ν : Measure α, ∫⁻ x : T, F x ∂ν.comap Subtype.val = ∫⁻ x, H x ∂ν := by
    intro F hF
    let H := Function.extend (Subtype.val : T → α) F 0
    have mH : Measurable H := emb.measurable_extend hF measurable_const
    refine ⟨T.indicator H,mH.indicator m,fun ν => ?_⟩
    have he := emb.map_comap ν
    rw [Subtype.range_val] at he
    rw [lintegral_indicator m,← he,emb.lintegral_map]
    exact lintegral_congr_ae (ae_of_all _ fun x => (Subtype.val_injective.extend_apply F 0 x).symm)
  constructor
  · intro F hF
    obtain ⟨H,mH,eq⟩ := ext F hF
    simp_rw [eq]
    exact a.me H mH
  · intro F hF
    obtain ⟨H,mH,eq⟩ := ext F hF
    simp_rw [eq]
    exact a.eq H mH

theorem md (ms : MeasurableSet S) {ys : ℝ} (a : FH.PF.Md5 M mG g agree ys)
    (b : FH.BR.CutR (keep M S) g) :
    FH.PF.Md5 (keep M S) mG g (agrees M S agree) ys := by
  refine ⟨⟨a.ev.un,(comap_m ms).comp a.ev.mmu,?_⟩,b,fun Q ω ω' => a.off Q ω.1 ω'.1,
    fun y => (a.wm y).comp measurable_subtype_coe,?_⟩
  · intro G
    letI := a.ev.fin G
    exact finite ms _
  · intro y hy
    obtain ⟨K,hK⟩ := a.tot y hy
    exact ⟨K,fun G => (lint_le ms _ (fun ω => ‖M.w y ω‖ₑ)).trans (hK G)⟩

end FH.RiskH.NP.Part

namespace FH.RiskH.NP.General
open FH.RiskH.General
open FH.R6 FH.RiskH.NP.Part FH.RiskH.Part
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {hor : Bool}
theorem rho_chosen (Q : CbB d J) {Go : Finset (MkB d J)} (ho : ∀ z ∈ Go, z.cell ∉ cls' (d := d) (J := J) Q.1) : ∀ᵐ e ∂rhoC P g Q.1 Go, ∃ ω : chosen g d J, extC Q.1 ω.1.1 Go = e := by
  classical
  have Gf : (Go.filter fun z => ¬ 0 < dep Q.1 z.cell) = Go := Finset.filter_true_of_mem fun z hz q => ho z hz (dep_cls q)
  -- records with the marks `Go`
  have mS : MeasurableSet {e : ExB d J | e.2.2.2 = Go} := e_G (show MeasurableSet {G : Finset (MkB d J) | G = Go} from trivial)
  have hfree := fine_exterior P g Q.1 Go
  unfold rhoC at hfree ⊢
  rw [ae_withDensity_iff (Xd_meas P g Q.1)] at hfree ⊢
  have a : ∀ᵐ e ∂(Measure.sum fun c : R6.KT d × Ls d × (R6.KT d × R6.KT d) => ((volume : Measure (Fin c.2.1.1 → ℝ)).restrict (HX.Sh.Sx 0 J c.2.1.1)).map (Er Go c.2.2 c.1 c.2.1.2)), e.2.2.2 = Go := by
    rw [Measure.ae_sum_iff]
    exact fun c => (ae_map_iff (Er_meas Go _ _ _).aemeasurable mS).2 (ae_of_all _ fun t => rfl)
  filter_upwards [a,hfree] with e he hs hX
  have hA : Aok Q.1 J e := by by_contra q; exact hX (if_neg q)
  exact ⟨⟨⟨star Q.1 e, star_can (cb_len Q) hA.1⟩, Fine.star (hs hX) Q.1⟩, star_ext (cb_len Q) hA (Gf.trans he.symm)⟩

abbrev model (g : ℝ) (d J : ℕ) [NeZero d] [NeZero J] (P : Params) (hor : Bool) :=
  keep (pmC d J P hor) (chosen g d J)

theorem cut (hg : 0 ≤ g) : FH.BR.CutR (model g d J P hor) g := by
  have h := cover g d J P hor
  have a : FH.BR.CutR (pmC d J P hor) g := cutC hg
  refine ⟨⟨fun Q y ω => a.split Q y ω.1,?_,?_⟩,fun Q y ω ω' => a.wo_ext Q y ω.1 ω'.1⟩
  · intro Q Gi Go e hi
    have t := ae_val h.ms (a.glue Q Gi Go e hi)
    exact t.mono fun _ hω ω' => hω ω'.1
  · intro Q Go ho
    refine ⟨rhoC P g Q.1 Go,inferInstanceAs (SFinite (rhoC (d:=d) (J:=J) P g Q.1 Go)),rho_chosen Q ho,?_⟩
    intro Gi hi F hF
    exact dis (dg (dgC (P:=P) hg Q (Gi:=Gi) (Go:=Go) hi ho) h.ms) hF

end FH.RiskH.NP.General
#print axioms FH.RiskH.NP.General.cut
#print axioms FH.RiskH.NP.Part.md

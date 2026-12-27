/-
Locality against observables that are local only among simple histories.
Both torus agreement and weak (free-action) agreement are allowed.
-/
import FH.Clip_NP_General_Mod
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.General
open FH.RiskH.General
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

variable {Q : Box} {X : Finset (RC d J)} {G : Finset (MkB d J)}

def sees (b : Bool) : Finset (RC d J) → HB d J → HB d J → Prop :=
  if b then Weak.ag else agB

theorem sym {b : Bool} {ω ω' : HB d J} (h : sees b X ω ω') : sees b X ω' ω := by
  cases b
  · exact R6.agB.symm' h
  · exact Weak.ag.symm' h

theorem relate {b : Bool} (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : sees b X ω ω') {G₁ G₂ : Finset (MkB d J)} (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    (hc : Can J (glu Q G (extC Q ω.1 G₁) c t)) (hK : Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)) :
    ∃ hc' : Can J (glu Q G (extC Q ω'.1 G₂) c t), Kin Q J (extC Q ω'.1 G₂).1 (extC Q ω'.1 G₂).2.1 (glu Q G (extC Q ω'.1 G₂) c t) ∧ sees b X ⟨_, hc⟩ ⟨_, hc'⟩ ∧
      ∀ x s, inS Q x → inT Q J s → 0 < s → s < J → vl (glu Q G (extC Q ω.1 G₁) c t) x s = vl (glu Q G (extC Q ω'.1 G₂) c t) x s := by
  cases b
  · exact R6.glu_loc hl hG hX H c ht hc hK
  · exact Weak.glu_loc hl hG hX H c ht hc hK

variable (P : Params) (g : ℝ) {b : Bool}
theorem Kf_loc (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : sees b X ω ω') (G₁ G₂ : Finset (MkB d J)) (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (t i))
    (b1 : Bare g (extC Q ω.1 G₁).2.2.1) (b2 : Bare g (extC Q ω'.1 G₂).2.2.1)
    (hs : Simple (glu Q G (extC Q ω.1 G₁) c t))
    (h' : Simple (glu Q G (extC Q ω'.1 G₂) c t))
    {F : Hs d → ℝ≥0∞} (hF : ∀ ω ω' : HB d J, Fine g ω.1 → Fine g ω'.1 → sees b X ω ω' → F ω.1 = F ω'.1) :
    Kf P g Q F (extC Q ω.1 G₁) (glu Q G (extC Q ω.1 G₁) c t) = Kf P g Q F (extC Q ω'.1 G₂) (glu Q G (extC Q ω'.1 G₂) c t) := by
  classical
  unfold Kf
  by_cases h : Can J (glu Q G (extC Q ω.1 G₁) c t) ∧ Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)
  · obtain ⟨hc', K', A, V⟩ := relate hl hG hX H (G₂ := G₂) c ht h.1 h.2
    have D := Din_loc P g h.1 hc' (fun a ha => by
      rw [mem_glu, mem_glu]
      exact or_congr ⟨fun m => absurd ha ((Rok_ext Q ω G₁).out a m), fun m => absurd ha ((Rok_ext Q ω' G₂).out a m)⟩ Iff.rfl) V
    rw [if_pos h, if_pos ⟨hc', K'⟩]
    by_cases z : Din P g Q J (glu Q G (extC Q ω.1 G₁) c t) = 0
    · rw [← D,z,zero_mul,zero_mul]
    · rw [hF ⟨_, h.1⟩ ⟨_, hc'⟩ ⟨hs,din_bare ht b1 z⟩ ⟨h',din_bare ht b2 (D ▸ z)⟩ A,D]
  · rw [if_neg h, if_neg fun h' => h ?_]
    obtain ⟨hc', K', -, -⟩ := relate hl hG hX (sym H) (G₂ := G₁) c ht h'.1 h'.2
    exact ⟨hc', K'⟩
/-- **locality of the kernels** -/
theorem kloc (hl : Q.len < J) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : sees b X ω ω') (G₁ G₂ : Finset (MkB d J)) (hs : Fine g ω.1) (hs' : Fine g ω'.1) {F : HB d J → ℂ} (mF : Measurable F) (hF : ∀ ω ω', Fine g ω.1 → Fine g ω'.1 → sees b X ω ω' → F ω = F ω') :
    ∫ ω, F ω ∂kerC P g Q G (extC Q ω.1 G₁) = ∫ ω, F ω ∂kerC P g Q G (extC Q ω'.1 G₂) := by
  classical
  have e : (kerC P g Q G (extC Q ω.1 G₁)).map F = (kerC P g Q G (extC Q ω'.1 G₂)).map F := by
    ext B hB
    rw [Measure.map_apply mF hB, Measure.map_apply mF hB, ← lintegral_indicator_one (mF hB), ← lintegral_indicator_one (mF hB)]
    let I : HB d J → ℝ≥0∞ := (F ⁻¹' B).indicator 1
    have mI : Measurable I := measurable_one.indicator (mF hB)
    let I' : Hs d → ℝ≥0∞ := Function.extend Subtype.val I 0
    have mI' : Measurable I' := FH.PD.val_emb.measurable_extend mI measurable_const
    have eI : ∀ ω : HB d J, I' ω.1 = I ω := fun ω => Subtype.val_injective.extend_apply I 0 ω
    have hI : ∀ ω ω' : HB d J, Fine g ω.1 → Fine g ω'.1 → sees b X ω ω' → I' ω.1 = I' ω'.1 := fun ω ω' hw hw' h => by
      rw [eI, eI]; simp only [I, Set.indicator_apply, Set.mem_preimage, hF ω ω' hw hw' h, Pi.one_apply]
    show ∫⁻ ω, I ω ∂_ = ∫⁻ ω, I ω ∂_
    simp only [← eI]
    rw [ker_lint P g Q G _ mI', ker_lint P g Q G _ mI', if_pos (Rok_ext Q ω G₁), if_pos (Rok_ext Q ω' G₂)]
    refine tsum_congr fun c => lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (Ti_meas Q _),
      ae_restrict_of_ae (Bridge.fresh_ae (extC Q ω.1 G₁) _),
      ae_restrict_of_ae (Bridge.fresh_ae (extC Q ω'.1 G₂) _)] with t ht hf hf'
    have h := (glu_iff (fun _ _ => True) G (c:=c) hf ht.1.2.injective).mpr (Apart.ext hs.1 Q G₁)
    have h' := (glu_iff (fun _ _ => True) G (c:=c) hf' ht.1.2.injective).mpr (Apart.ext hs'.1 Q G₂)
    exact Kf_loc P g hl hG hX H G₁ G₂ c ht.2 (Fine.ext hs Q G₁).2 (Fine.ext hs' Q G₂).2 h h' hI
  have i : ∀ ν : Measure (HB d J), ∫ ω, F ω ∂ν = ∫ z, z ∂ν.map F := fun ν => (integral_map mF.aemeasurable aestronglyMeasurable_id).symm
  rw [i, i, e]

theorem localK (hor : Bool) (b : Bool) :
    Part.LocalK (pmC d J P hor) g (chosen g d J) (sees b) :=
  fun Q _ _ p q hp hq hX hG hs _ mF hF => kloc P g (len_lt Q) hG hX hs.1 p.2 q.2 hp hq mF hF

end FH.RiskH.NP.General
#print axioms FH.RiskH.NP.General.localK

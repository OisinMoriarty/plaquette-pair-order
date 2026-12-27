/-
FH.W18_Merge. The proof of `PE.C3S_of` for an ARBITRARY integrand: if `H (al ω) γ = H₁ (be ω) γ` on the tagged configurations, the sum over the families with
`1/n!` is ONE integral over the valid configurations (`merge_gen`). Also the pointwise facts for the probes: failed labels add up over the
components at every time `0 ≤ t ≤ J` (`failed_fam`, both ends included), and products over the vertices with their times (`prod_time`).
No axioms, no `sorry`.
-/
import FH.W18_Term
import FH.PE_C3S
import FH.C86B_Failed
open MeasureTheory FH.C FH.AR FH.HI FH.PA FH.PB FHG FH.PE
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W18
open Classical
section gen
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S} {N : ℕ}
/-- products over the vertices, with the times -/
theorem prod_time {M : Type*} [CommMonoid M] (ω : OQ Y N) (f : ℝ → Y.V → M) :
    ∏ k : Fin (be ω).1.1, f ((be ω).2 k) ((be ω).1.2.1 k) = ∏ i, ∏ k : Fin (al ω i).1.1, f ((al ω i).2 k) ((al ω i).1.2.1 k) := by
  have := (eq0 ω.1).prod_comp fun k => f (ω.2 k) (ω.1.2.1 k).1
  rw [Fintype.prod_sigma] at this; exact this.symm
/-- the end of the period is its beginning -/
theorem stt_end {β : ℝ} (hβ : 0 ≤ β) {ω : Y.Ω} (h : ω.2 ∈ Simp ω.1.1 β) (v : Valid true ω) : stt ω β = stt ω 0 := by
  have a : Nt ω.2 β = ω.1.1 := by
    unfold Nt; rw [Finset.filter_true_of_mem fun k _ => (h.1 k).2.le, Finset.card_univ, Fintype.card_fin]
  have z : Nt ω.2 0 = 0 := by
    unfold Nt; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun k _ => not_le.2 (h.1 k).1
  unfold stt; rw [a, z]
  have := v.seam; rw [if_pos rfl] at this; exact this
variable {nbr : S → S → Prop} {J : ℕ} {Z : Fin N → Finset (S × Fin J)}
/-- at one site and one time at most one component is failed -/
theorem elim_fam (hJ : 0 < J) (hZ : Apt nbr Z) {ω : OQ Y N} (h : ω ∈ GG nbr Z) (F : Y.Λ → ℝ) (x : S) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ J) :
    (stt (be ω) t x).elim 0 F = ∑ i, (stt (al ω i) t x).elim 0 F := by
  have key : ∀ t : ℝ, 0 ≤ t → t < J → (stt (be ω) t x).elim 0 F = ∑ i, (stt (al ω i) t x).elim 0 F := fun t h0 h1 => by
    have r := (be_mem hJ hZ h).2
    simp only [r.st _ t h0 h1]
    by_cases hx : stt (be ω) t x = none
    · rw [hx]; symm; exact Finset.sum_eq_zero fun i _ => by unfold cut; rw [hx, ite_self]; rfl
    · obtain ⟨i, z⟩ := r.ow t h0 h1 x hx
      rw [Finset.sum_eq_single i]
      · unfold cut; rw [if_pos z]
      · intro j _ n; unfold cut; rw [if_neg (hZ.t.dj i j x _ n.symm z)]; rfl
      · intro c; exact absurd (Finset.mem_univ _) c
  rcases h1.lt_or_eq with h1 | rfl
  · exact key t h0 h1
  · have b := (be_mem hJ hZ h).1
    rw [stt_end h0 b.1 b.2.1.1]
    simp only [fun i => stt_end h0 (h.2 i).1 (h.2 i).2.1.1]
    exact key 0 le_rfl (by exact_mod_cast hJ)
end gen
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
theorem failed_fam {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)} (hZ : Apt (nbS d) Z) {ω : OQ (Ysy b ε hor d) N} (h : ω ∈ GG (nbS d) Z) (x : Pl d) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ J) :
    C86B.failedQ b ε hor (be ω) x t = ∑ i, C86B.failedQ b ε hor (al ω i) x t := elim_fam (NeZero.pos J) hZ h b.q x h0 h1
/-- one configuration -/
def oneF (g : ℝ) (y : C.Fld) (H₁ : (𝐘).Ω → HB d J → ℂ) (ω : (𝐘).Ω) : ℂ :=
  swF b ε P hor d J y ω * ∫ γ : HB d J, (if veto b ε hor d J γ.1 ω then 1 else 0) * H₁ ω γ ∂muB P J g (mkB b ε hor d J (ω, false))
theorem mu_fam {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)} (g : ℝ) (ω : OQ (Ysy b ε hor d) N) :
    muB P J g (Finset.univ.biUnion fun i => mkB b ε hor d J (al ω i, false)) = muB P J g (mkB b ε hor d J (be ω, false)) := by
  refine FH.PC.muB_congr P g fun z hz => ?_
  rw [Finset.mem_biUnion]
  cases z with
  | un x u a a' s =>
    simp only [FH.PD.un_mem, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, k, hk⟩; exact ⟨(lq ω.1 i).get k, hk⟩
    · rintro ⟨k, hk⟩
      obtain ⟨a, e⟩ := List.mem_iff_get.1 ((lq_mem ω.1 _ k).2 rfl)
      refine ⟨(ω.1.2.1 k).2, a, ?_⟩
      rw [← e] at hk; exact hk
  | _ => exact absurd rfl hz
theorem veto_fam {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)} (hZ : Apt (nbS d) Z) {ω : OQ (Ysy b ε hor d) N} (h : ω ∈ GG (nbS d) Z) (ω₀ : HB d J) :
    (∀ i, veto b ε hor d J ω₀.1 (al ω i)) ↔ veto b ε hor d J ω₀.1 (be ω) := by
  have hJ : 0 < J := NeZero.pos J
  obtain ⟨bm, r⟩ := be_mem hJ hZ h
  have rg : ∀ t : ℝ, 0 < t → t < J → ∀ x, (∀ i, stt (al ω i) t x = none) ↔ stt (be ω) t x = none := fun t t0 tJ x => by
    simp only [r.st _ t t0.le tJ]
    constructor
    · intro H; by_contra c; obtain ⟨i, z⟩ := r.ow t t0.le tJ x c
      have := H i; unfold cut at this; rw [if_pos z] at this; exact c this
    · intro H i; unfold cut; rw [H, ite_self]
  constructor
  · intro H
    refine ⟨fun i x h1 h2 => ?_, fun x t t0 tJ hx => ?_⟩
    · exact (rg _ (ω₀.2.tm i).1 (ω₀.2.tm i).2 x).1 fun j => (H j).1 i x h1 h2
    · by_contra c
      exact hx ((rg t t0 tJ x).1 fun j => by by_contra q; exact c ((H j).2 x t t0 tJ q))
  · intro H j
    refine ⟨fun i x h1 h2 => ?_, fun x t t0 tJ hx => ?_⟩
    · exact (rg _ (ω₀.2.tm i).1 (ω₀.2.tm i).2 x).2 (H.1 i x h1 h2) j
    · exact H.2 x t t0 tJ fun q => hx ((rg t t0 tJ x).2 q j)
/-- the integrand of a family is that of the merged configuration -/
theorem famF_be (hD : D.Good) {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)} (hZ : Apt (nbS d) Z) (g : ℝ) (y : C.Fld) {ω : OQ (Ysy b ε hor d) N} (h : ω ∈ GG (nbS d) Z)
    (H : (Fin N → (𝐘).Ω) → HB d J → ℂ) (H₁ : (𝐘).Ω → HB d J → ℂ) (e : ∀ γ, H (al ω) γ = H₁ (be ω) γ) : famF b ε P hor d J g y H (al ω) = oneF b ε P hor d J g y H₁ (be ω) := by
  unfold famF oneF
  rw [← sw_fam b ε P hor d J hD hZ y h, mu_fam (Z := Z) b ε P hor d J g ω]; congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ => ?_)
  dsimp only; rw [e, pite]; congr 1
  exact if_congr (veto_fam b ε hor d J hZ h γ) rfl rfl
/-- one family -/
theorem fam_int_gen (hD : D.Good) (g : ℝ) (y : C.Fld) {N : ℕ} {Z : Fin N → Finset (Sl d × Fin J)} (hZ : Apt (nbS d) Z)
    (H : (Fin N → (𝐘).Ω) → HB d J → ℂ) (H₁ : (𝐘).Ω → HB d J → ℂ) (e : ∀ ω ∈ GG (nbS d) Z, ∀ γ, H (al ω) γ = H₁ (be ω) γ)
    (hm : AEStronglyMeasurable (oneF b ε P hor d J g y H₁) (((𝐘).ref J).restrict {ω | Valid true ω})) :
    ∫ ω, famF b ε P hor d J g y H ω ∂(Measure.pi fun i => ((𝐘).ref J).restrict (VF b ε hor d J (Z i))) = ∫ ω in VF b ε hor d J (Finset.univ.biUnion Z), oneF b ε P hor d J g y H₁ ω ∂(𝐘).ref J := by
  have hJ : 0 < J := NeZero.pos J
  have sub : ∀ Z : Finset (Sl d × Fin J), SS (nbS d) Z ⊆ VF b ε hor d J Z := fun Z ω h => h.2.1
  have mV : ∀ Z : Finset (Sl d × Fin J), MeasurableSet (VF b ε hor d J Z) := fun Z => FH.PC.foot_meas J Z
  have mS : ∀ Z : Finset (Sl d × Fin J), MeasurableSet (SS (Y := 𝐘) (nbS d) Z) := fun Z => SS_meas Z
  have e2 : ∫ ω in VF b ε hor d J (Finset.univ.biUnion Z), oneF b ε P hor d J g y H₁ ω ∂(𝐘).ref J = ∫ ω in SS (nbS d) (Finset.univ.biUnion Z), oneF b ε P hor d J g y H₁ ω ∂(𝐘).ref J := by
    refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (mV _).nullMeasurableSet (sub _) ((FH.PC.ref_simp 𝐘 (J:ℝ)).mono fun ω hω h => ?_)
    by_contra c; exact h.2 ⟨hω, h.1, fun k => sw_conn b ε P hor d J y ω (left_ne_zero_of_mul c) k⟩
  rw [e2, shuffle hJ hZ (Ψ := fun ω => famF b ε P hor d J g y H ω) (hm.mono_measure (Measure.restrict_mono (fun ω h => h.2.1.1) le_rfl))
    fun ω h => famF_be b ε P hor d J hD hZ g y h H H₁ (e ω h)]
  rw [← Measure.restrict_pi_pi, ← Measure.restrict_pi_pi]
  refine setIntegral_eq_of_subset_of_ae_diff_eq_zero (MeasurableSet.univ_pi fun i => mV _).nullMeasurableSet (Set.pi_mono fun i _ => sub _) ?_
  have sm : ∀ᵐ ω ∂(Measure.pi fun _ : Fin N => (𝐘).ref J), ∀ i, (ω i).2 ∈ Simp (ω i).1.1 J := by
    rw [ae_all_iff]; intro i
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin N => (𝐘).ref J) i).ae (FH.PC.ref_simp 𝐘 (J:ℝ))
  filter_upwards [sm] with ω hω h
  by_contra c
  have c := Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul c)
  exact h.2 fun i _ => ⟨hω i, h.1 i trivial, fun k => sw_conn b ε P hor d J y (ω i) (c i (Finset.mem_univ i)) k⟩
/-- **the sum over the families is one integral** -/
theorem merge_gen (hD : D.Good) (g : ℝ) (y : C.Fld) (H : ∀ n : ℕ, (Fin n → (𝐘).Ω) → HB d J → ℂ) (H₁ : (𝐘).Ω → HB d J → ℂ)
    (e : ∀ (n : ℕ) (Z : Fin n → Finset (Sl d × Fin J)), Apt (nbS d) Z → ∀ ω ∈ GG (nbS d) Z, ∀ γ, H n (al ω) γ = H₁ (be ω) γ)
    (int : IntegrableOn (oneF b ε P hor d J g y H₁) {ω | Valid true ω} ((𝐘).ref J)) :
    (∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * ∑' Z : Fin n → CZ d J, if Pairwise fun i j => Apart d J (Z i).1 (Z j).1 then
      ∫ ω, famF b ε P hor d J g y (H n) ω ∂Measure.pi fun i => FH.PC.refZ b ε hor d J (Z i).1 else 0) =
    ∫ ω in {ω : (𝐘).Ω | Valid true ω}, oneF b ε P hor d J g y H₁ ω ∂(𝐘).ref J := by
  let t : Finset (Sl d × Fin J) → ℂ := fun Z => ∫ ω in VF b ε hor d J Z, oneF b ε P hor d J g y H₁ ω ∂(𝐘).ref J
  have L : ∫ ω in {ω : (𝐘).Ω | Valid true ω}, oneF b ε P hor d J g y H₁ ω ∂(𝐘).ref J = ∑ Z, t Z := by
    have e : {ω : (𝐘).Ω | Valid true ω} = ⋃ Z : Finset (Sl d × Fin J), VF b ε hor d J Z := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_setOf_eq]; exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩
    rw [e]; exact integral_iUnion_fintype (fun Z => FH.PC.foot_meas J Z) (fun Z Z' n => Set.disjoint_left.2 fun ω h h' => n (h.2.symm.trans h'.2)) fun Z => int.mono_set fun ω h => h.1
  symm
  refine L.trans ((fam_count (cadj_symm d J) t).symm.trans ?_)
  refine tsum_congr fun n => congrArg _ (tsum_congr fun Z => ?_)
  by_cases p : Pairwise fun i j => Apart d J (Z i).1 (Z j).1
  · rw [if_pos (show Pairwise fun i j => Apa (cadj (nbS d) J true) (Z i).1 (Z j).1 from p), if_pos p]
    unfold FH.PC.refZ; rw [mul_one]
    refine Eq.trans ?_ (fam_int_gen b ε P hor d J hD g y (Z := fun i => (Z i).1) (fun i j n => p n) (H n) H₁ (e n _ fun i j n => p n) int.aestronglyMeasurable).symm
    show t _ = t _; congr 1; ext c; simp only [Finset.mem_biUnion]
  · rw [if_neg (show ¬ Pairwise fun i j => Apa (cadj (nbS d) J true) (Z i).1 (Z j).1 from p), if_neg p]
end FH.W18
#print axioms FH.W18.elim_fam
#print axioms FH.W18.merge_gen

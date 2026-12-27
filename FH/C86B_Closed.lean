/-
H.8. The unconditioned path measure muB. The support argument retains
every timed prescribed unit, for arbitrary finite marker sets. Empty
markers specialize this to the bare path. The g = 0 pin case is automatic.
-/
import FH.C86B_Ordinary

open FH.PA FH.PB FH.R6 MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.C86B
open Classical

variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {G : Finset (MkB d J)}
  {ω : Hs d}

/-- A measurable version of completeness of the list, valid before imposing Can. -/
def Listed (G : Finset (MkB d J)) (ω : Hs d) : Prop :=
  (∀ i, isMk (ω.1.2.2 i) = true →
    ∃ a : ↥(unB G).toFinset, ω.2 i = a.1.1 ∧ ω.1.2.2 i = a.1.2) ∧
  ∀ a : ↥(unB G).toFinset, ∃ i, ω.2 i = a.1.1 ∧ ω.1.2.2 i = a.1.2

omit [NeZero J] in
lemma listed_meas (G : Finset (MkB d J)) : MeasurableSet {γ : Hs d | Listed G γ} := by
  refine hs_set fun c => ?_
  have m (i : Fin c.1) (a : ↥(unB G).toFinset) :
      MeasurableSet {t : Fin c.1 → ℝ | t i = a.1.1 ∧ c.2.2 i = a.1.2} :=
    mand (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      (MeasurableSet.const _)
  exact mand (mall fun i => mimp (isMk (c.2.2 i) = true) (mex (m i)))
    (mall fun a => mex fun i => m i a)

lemma Listed.perm (h : Listed G ω) (hc : Can J ω) :
    ((acs ω).filter fun a => isMk a.2).Perm (unB G) := by
  have hd : (acs ω).Nodup := (srt_pw hc).imp fun h eq => by subst eq; exact lt_irrefl _ h
  refine (List.perm_ext_iff_of_nodup (hd.filter _) (unB_distinct G)).2 fun a => ?_
  rw [List.mem_filter, mem_acs']
  constructor
  · rintro ⟨⟨i,rfl⟩,hm⟩
    obtain ⟨z,ht,hz⟩ := h.1 i hm
    rw [show (ω.2 i,ω.1.2.2 i) = z.1 from Prod.ext ht hz]
    exact List.mem_toFinset.1 z.2
  · intro ha
    obtain ⟨i,ht,hz⟩ := h.2 ⟨a, List.mem_toFinset.2 ha⟩
    refine ⟨⟨i,Prod.ext ht hz⟩,?_⟩
    obtain ⟨z,_,h⟩ := mem_unB.1 ha
    cases z with
    | un x u l l' s => rw [← Option.some.inj h]; rfl
    | _ => cases h

omit [NeZero J] in
lemma listed_hc (G : Finset (MkB d J)) (α : Pl d → Letter) {n : ℕ}
    (ev : Fin n → EvT d) (t : Fin n → ℝ) : Listed G (FH.PD.hc (unB G) α ev t) := by
  let δ := FH.PD.hc (unB G) α ev t
  have m : ∀ a, a ∈ acs δ ↔
      a ∈ List.ofFn (fun i => (t i, (Sum.inl (ev i) : Ac d))) ∨ a ∈ unB G := by
    intro a
    unfold δ FH.PD.hc
    rw [acs_mkH', (skt_pm _).mem_iff, List.mem_append]
  constructor
  · intro i hm
    have a : (δ.2 i,δ.1.2.2 i) ∈ acs δ := mem_acs'.2 ⟨i,rfl⟩
    rcases (m _).1 a with ha | ha
    · obtain ⟨j,hj⟩ := List.mem_ofFn.1 ha
      have h' : isMk (δ.1.2.2 i) = false := by rw [← (Prod.mk.inj hj).2]; rfl
      exact absurd hm (by rw [h']; simp)
    · exact ⟨⟨_, List.mem_toFinset.2 ha⟩, rfl, rfl⟩
  · intro a
    obtain ⟨i,h⟩ := mem_acs'.1 ((m a.1).2 (.inr (List.mem_toFinset.1 a.2)))
    exact ⟨i, Prod.ext_iff.1 h⟩

structure ClosedPath (P : Params) (G : Finset (MkB d J)) (ω : Hs d) : Prop where
  can : Can J ω
  closes : cls J ω
  units : ((acs ω).filter fun a => isMk a.2).Perm (unB G)
  live : ∀ i, am P 0 (ω.1.2.2 i) ≠ 0

theorem closed_muB (P : Params) (G : Finset (MkB d J)) :
    ∀ᵐ γ : HB d J ∂muB P J 0 G, ClosedPath P G γ.1 := by
  let S := {ω : Hs d | cls J ω ∧ Listed G ω}
  have m : MeasurableSet S := FH.PD.cls_meas.inter (listed_meas G)
  let H := Sᶜ.indicator (fun _ => (1 : ℝ≥0∞))
  have mH : Measurable H := measurable_const.indicator m.compl
  have z : ∫⁻ γ : HB d J, H γ.1 ∂muB P J 0 G = 0 := by
    rw [FH.PD.muB_lint P 0 G mH]
    refine Finset.sum_eq_zero fun α _ => ENNReal.tsum_eq_zero.2 fun n =>
      Finset.sum_eq_zero fun ev _ => ?_
    refine (lintegral_congr (fun t => ?_)).trans lintegral_zero
    dsimp only
    split_ifs with h
    · have hv : FH.PD.hc (unB G) α ev t ∈ S := ⟨h.2,listed_hc G α ev t⟩
      unfold H
      rw [Set.indicator_of_notMem (show FH.PD.hc (unB G) α ev t ∉ Sᶜ from fun hc => hc hv),
        mul_zero]
    · rfl
  have h₁ := (lintegral_eq_zero_iff (mH.comp measurable_subtype_coe)).1 z
  let ρ : Hs d → ℝ≥0∞ := fun γ =>
    FHG.er ((∏ i, am P 0 (γ.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J γ fun _ _ => True))
  have mρ : Measurable ρ :=
    ENNReal.measurable_ofReal.comp ((FH.PD.nm_meas fun c => ∏ i, am P 0 (c.2.2 i)).mul
      (Real.measurable_exp.comp (FH.PD.ocR_meas.const_mul _)))
  have h₂ : ∀ᵐ γ : HB d J ∂muB P J 0 G, ρ γ.1 ≠ 0 := ae_nonzero mρ
  filter_upwards [h₁,h₂] with γ hγ hn
  have hv : γ.1 ∈ S := by
    by_contra hc
    have h : H γ.1 = 0 := hγ
    unfold H at h
    rw [Set.indicator_of_mem (show γ.1 ∈ Sᶜ from hc)] at h
    exact one_ne_zero h
  refine ⟨γ.2,hv.1,hv.2.perm γ.2,fun i hi => hn ?_⟩
  unfold ρ
  rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, zero_mul]
  exact ENNReal.ofReal_zero

theorem ClosedPath.source (h : ClosedPath P G ω) : ∀ z ∈ G, z.src = 0 := by
  intro z hz
  cases z with
  | ps _ _ => rfl
  | ed _ _ _ => rfl
  | un x u p q s =>
    by_contra hs
    let a : ℝ × Ac d := (u.1, .inr ([(x,p,q)], some s, decide (s ≠ 0)))
    have m : a ∈ unB G := mem_unB.2 ⟨_,hz,rfl⟩
    obtain ⟨i,hi⟩ := mem_acs'.1 (List.mem_filter.1 (h.units.mem_iff.2 m)).1
    have nz := h.live i
    have hname : ω.1.2.2 i = a.2 := (Prod.ext_iff.1 hi).2
    rw [hname] at nz
    exact nz (show (if s ≠ 0 then (0:ℝ) else 1) = 0 from if_pos hs)

theorem muB_zero_of_source (P : Params) (hs : ∃ z ∈ G, z.src ≠ 0) : muB P J 0 G = 0 := by
  obtain ⟨z,hz,hn⟩ := hs
  have hx : ∀ᵐ γ : HB d J ∂muB P J 0 G, False := by
    filter_upwards [closed_muB P G] with γ h
    exact hn (h.source z hz)
  rw [ae_iff] at hx
  exact Measure.measure_univ_eq_zero.mp (by simpa using hx)

end FH.C86B
#print axioms FH.C86B.listed_meas
#print axioms FH.C86B.Listed.perm
#print axioms FH.C86B.listed_hc
#print axioms FH.C86B.closed_muB
#print axioms FH.C86B.ClosedPath.source
#print axioms FH.C86B.muB_zero_of_source

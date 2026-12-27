/-
H.8. A single full-measure set for every sample and every subinterval.
The kernel here is the actual glued kernel of pmC at g = 0. No allowance
for deleting an exceptional set after seeing the times or the test row.
-/
import FH.C86B_Faces
import FH.R6_Cut

open MeasureTheory FH.PA FH.PB FH.R6
open scoped ENNReal
noncomputable section
namespace FH.C86B
open Classical

variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {ω : Hs d} {e : ExB d J}
    {G : Finset (MkB d J)} {P : Params}

omit [NeZero J] in
lemma ae_subtype {μ : Measure (Hs d)} {p : Hs d → Prop}
    (h : ∀ᵐ γ ∂μ, p γ) : ∀ᵐ γ : HB d J ∂μ.comap Subtype.val, p γ.1 := by
  rw [ae_iff, FH.PD.val_emb.comap_apply]
  rw [ae_iff] at h
  exact measure_mono_null (by rintro _ ⟨z,hz,rfl⟩; exact hz) h

omit [NeZero J] in
lemma ae_nonzero {μ : Measure (Hs d)} {f : Hs d → ℝ≥0∞} (hf : Measurable f) :
    ∀ᵐ γ : HB d J ∂(μ.withDensity f).comap Subtype.val, f γ.1 ≠ 0 := by
  refine ae_subtype (p := fun γ => f γ ≠ 0) ?_
  rw [ae_withDensity_iff hf]
  exact ae_of_all _ fun _ h => h

/-- In particular, no free pin or nonzero source can be present in the interior. -/
lemma live (P : Params) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) :
    ∀ᵐ γ : HB d J ∂kerC P 0 Q G e, ∀ i,
      inA Q J (γ.1.2 i,γ.1.1.2.2 i) → am P 0 (γ.1.1.2.2 i) ≠ 0 := by
  unfold kerC
  split_ifs
  · filter_upwards [ae_nonzero (J := J) (Din_meas (J := J) (d := d) P 0 Q)]
      with γ hγ
    intro i hi he
    apply hγ
    unfold Din
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [if_pos hi, he]), zero_mul]
    exact ENNReal.ofReal_zero
  · simp

/-- Prescribed actions are compared as whole timed names, including the source. -/
def Reads (Q : Box) (G : Finset (MkB d J)) (ω : Hs d) : Prop :=
  (∀ i, inA Q J (ω.2 i,ω.1.2.2 i) → isMk (ω.1.2.2 i) = true →
    ∃ a : ↥(unB G).toFinset, ω.2 i = a.1.1 ∧ ω.1.2.2 i = a.1.2) ∧
  ∀ a : ↥(unB G).toFinset, ∃ i, ω.2 i = a.1.1 ∧ ω.1.2.2 i = a.1.2

lemma reads_meas (Q : Box) (G : Finset (MkB d J)) :
    MeasurableSet {γ : Hs d | Reads Q G γ} := by
  refine hs_set fun c => ?_
  have m (i : Fin c.1) (a : ↥(unB G).toFinset) :
      MeasurableSet {t : Fin c.1 → ℝ | t i = a.1.1 ∧ c.2.2 i = a.1.2} :=
    mand (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
      (MeasurableSet.const _)
  exact mand (mall fun i => mim (inA_mi (J := J) Q i (c.2.2 i))
    (mimp (isMk (c.2.2 i) = true) (mex (m i)))) (mall fun a => mex fun i => m i a)

omit [NeZero d] [NeZero J] in
lemma unB_distinct (G : Finset (MkB d J)) : (unB G).Nodup := by
  refine List.Nodup.filterMap (fun z z' a h h' => ?_) (Finset.nodup_toList _)
  cases z <;> simp only [MkB.act, Option.mem_def, reduceCtorEq] at h
  cases z' <;> simp only [MkB.act, Option.mem_def, reduceCtorEq] at h'
  rw [← h'] at h
  simp only [Option.some.injEq, Prod.mk.injEq, Sum.inr.injEq, List.cons.injEq] at h
  obtain ⟨h1, ⟨⟨h2,h3,h4⟩,-⟩,h5,-⟩ := h
  rw [MkB.un.injEq]
  exact ⟨h2, Subtype.ext h1, h3, h4, h5⟩

lemma unB_inside (hG : ∀ z ∈ G, 0 < dep Q z.cell) {a} (ha : a ∈ unB G) :
    inA Q J a ∧ isMk a.2 = true := by
  obtain ⟨z,hz,h⟩ := mem_unB.1 ha
  refine ⟨mark_in h (hG _ hz) (dep_in Q), ?_⟩
  cases z with
  | un x u l l' s => rw [← Option.some.inj h]; rfl
  | _ => cases h

/-- The comparison is an equality with multiplicity. Coincident disjoint
actions are counted separately even at the edge of a sampling cell. -/
theorem Reads.perm (h : Reads Q G ω) (hc : Can J ω)
    (hG : ∀ z ∈ G, 0 < dep Q z.cell) :
    ((acs ω).filter fun a => decide (inA Q J a) && isMk a.2).Perm (unB G) := by
  have hd : (acs ω).Nodup := (srt_pw hc).imp fun h eq => by subst eq; exact lt_irrefl _ h
  refine (List.perm_ext_iff_of_nodup (hd.filter _) (unB_distinct G)).2 fun a => ?_
  rw [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, mem_acs']
  constructor
  · rintro ⟨⟨i,rfl⟩,hi,hm⟩
    obtain ⟨z,ht,hz⟩ := h.1 i hi hm
    rw [show (ω.2 i,ω.1.2.2 i) = z.1 from Prod.ext ht hz]
    exact List.mem_toFinset.1 z.2
  · intro ha
    obtain ⟨i,ht,hz⟩ := h.2 ⟨a, List.mem_toFinset.2 ha⟩
    exact ⟨⟨i,Prod.ext ht hz⟩,unB_inside hG ha⟩

lemma ae_reads (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) :
    ∀ᵐ γ : HB d J ∂kerC P g Q G e, Reads Q G γ.1 := by
  refine ker_ae Q G e (reads_meas Q G) fun hr c t _ _ _ => ?_
  let δ := glu Q G e c t
  have m : ∀ a, a ∈ acs δ ↔
      (a ∈ acs e.2.2.1 ∨ a ∈ List.ofFn (fun i => (t i, (Sum.inl (c.1.2.2 i) : Ac d)))) ∨
      a ∈ unB G := by
    intro a
    rw [(acs_glu Q G e c t).mem_iff, List.mem_append, List.mem_append]
  constructor
  · intro i hi hm
    have a : (δ.2 i,δ.1.2.2 i) ∈ acs δ := mem_acs'.2 ⟨i,rfl⟩
    rcases (m _).1 a with (ha | ha) | ha
    · exact absurd hi (hr.out _ ha)
    · obtain ⟨j,hj⟩ := List.mem_ofFn.1 ha
      have h' : isMk (δ.1.2.2 i) = false := by rw [← (Prod.mk.inj hj).2]; rfl
      exact absurd hm (by rw [h']; simp)
    · exact ⟨⟨_, List.mem_toFinset.2 ha⟩, rfl, rfl⟩
  · intro a
    obtain ⟨i,h⟩ := mem_acs'.1 ((m a.1).2 (.inr (List.mem_toFinset.1 a.2)))
    exact ⟨i, Prod.ext_iff.1 h⟩

lemma ae_matches (P : Params) (g : ℝ) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (e : ExB d J) :
    ∀ᵐ γ : HB d J ∂kerC P g Q G e, Matches Q e γ.1 := by
  have a : ∀ᵐ γ : HB d J ∂kerC P g Q G e, extC Q γ.1 e.2.2.2 = e := by
    refine ker_ae Q G e (p := fun γ => extC Q γ e.2.2.2 = e)
      (extC_meas Q _ (measurableSet_singleton e)) fun hr c t ht hc hk => ?_
    refine ext_eq hc hr (fun a ha => ?_) (fun _ hx => if_neg hx) hk.2.1
      (Finset.filter_true_of_mem hr.mks)
    rw [(acs_glu Q G e c t).mem_iff, List.mem_append, List.mem_append]
    constructor
    · rintro ((m | m) | m)
      · exact m
      · obtain ⟨i,rfl⟩ := List.mem_ofFn.1 m
        exact absurd ⟨ht i,c.2.2 i⟩ ha
      · exact absurd (unB_inside hG m).1 ha
    · exact fun m => .inl (.inl m)
  filter_upwards [a] with γ h
  unfold Matches
  rw [← h]
  exact acs_mkH' _ _

/-- These conditions are proved from the definition of the kernel. They are
retained as a pointwise interface for signed weights and auxiliary data. -/
structure On (P : Params) (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) (ω : Hs d) : Prop where
  can : Can J ω
  kin : Kin Q J e.1 e.2.1 ω
  wall : Matches Q e ω
  units : ((acs ω).filter fun a => decide (inA Q J a) && isMk a.2).Perm (unB G)
  live : ∀ i, inA Q J (ω.2 i,ω.1.2.2 i) → am P 0 (ω.1.2.2 i) ≠ 0

/-- Simultaneous support lemma. In particular, the event of an invalid
record, or of a zero interior amplitude, needs no division by a mass. -/
theorem on_kernel (P : Params) (hG : ∀ z ∈ G, 0 < dep Q z.cell) (e : ExB d J) :
    ∀ᵐ γ : HB d J ∂kerC P 0 Q G e, On P Q G e γ.1 := by
  have k : ∀ᵐ γ : HB d J ∂kerC P 0 Q G e, Kin Q J e.1 e.2.1 γ.1 :=
    ker_ae Q G e (Kin_meas Q _ _) fun _ _ _ _ _ hk => hk
  filter_upwards [k, ae_reads P 0 Q G e, ae_matches P 0 hG e, live P Q G e] with γ hk hr hm hv
  exact ⟨γ.2,hk,hm,hr.perm γ.2 hG,hv⟩

/-- A prescribed pin has zero kernel at g = 0. In particular no pin can
appear through a nonzero marked numerator. -/
theorem On.source (h : On P Q G e ω) : ∀ z ∈ G, z.src = 0 := by
  intro z hz
  cases z with
  | ps _ _ => rfl
  | ed _ _ _ => rfl
  | un x u p q s =>
    by_contra hs
    let a : ℝ × Ac d := (u.1, .inr ([(x,p,q)], some s, decide (s ≠ 0)))
    have m : a ∈ unB G := mem_unB.2 ⟨_,hz,rfl⟩
    have hm := List.mem_filter.1 (h.units.mem_iff.2 m)
    have ha : inA Q J a := by
      have hmk := hm.2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hmk
      exact hmk.1
    obtain ⟨i,hi⟩ := mem_acs'.1 hm.1
    have nz := h.live i (by rw [hi]; exact ha)
    have hname : ω.1.2.2 i = a.2 := (Prod.ext_iff.1 hi).2
    rw [hname] at nz
    exact nz (show (if s ≠ 0 then (0:ℝ) else 1) = 0 from if_pos hs)

/-- An interior list containing a source at zero rate carries zero measure. -/
theorem kernel_zero_of_source (P : Params) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
    (e : ExB d J) (hs : ∃ z ∈ G, z.src ≠ 0) : kerC P 0 Q G e = 0 := by
  obtain ⟨z,hz,hn⟩ := hs
  have hx : ∀ᵐ γ : HB d J ∂kerC P 0 Q G e, False := by
    filter_upwards [on_kernel P hG e] with γ h
    exact hn (h.source z hz)
  rw [ae_iff] at hx
  exact Measure.measure_univ_eq_zero.mp (by simpa using hx)

/-- All two-time identities below take place on one null-set complement. -/
theorem kernel_proxy_balance (P : Params) (hl : Q.len < J)
    (hG : ∀ z ∈ G, 0 < dep Q z.cell) (e : ExB d J) :
    ∀ᵐ γ : HB d J ∂kerC P 0 Q G e, ∀ (x : Pl d) (s t : ℝ),
    0 ≤ s → s ≤ t → t ≤ J →
    proxy Q J γ.1 x t - proxy Q J γ.1 x s -
      (inside Q J γ.1 x t - inside Q J γ.1 x s) =
      boundary Q e x t - boundary Q e x s := by
  filter_upwards [on_kernel P hG e] with γ h
  exact proxy_balance hl h.can h.kin h.wall

end FH.C86B
#print axioms FH.C86B.ae_subtype
#print axioms FH.C86B.ae_nonzero
#print axioms FH.C86B.live
#print axioms FH.C86B.reads_meas
#print axioms FH.C86B.unB_distinct
#print axioms FH.C86B.unB_inside
#print axioms FH.C86B.Reads.perm
#print axioms FH.C86B.ae_reads
#print axioms FH.C86B.ae_matches
#print axioms FH.C86B.on_kernel
#print axioms FH.C86B.On.source
#print axioms FH.C86B.kernel_zero_of_source
#print axioms FH.C86B.kernel_proxy_balance

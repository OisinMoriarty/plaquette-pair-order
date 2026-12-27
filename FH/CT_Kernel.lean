/-
Transport of the one-cube kernel between two tori, for arbitrary functions of
the observed set. Both kernels are sums over free labels of images of the same
density; every positive term gives related histories.
-/
import FH.CT_InWeight
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}
variable {Q Q' : Box} {X : Finset (RC d J)} {ω : HB d J} {ω' : HB e K}
  {G G₁ : Finset (MkB d J)} {G' G₂ : Finset (MkB e K)}

lemma glued (i : A.Inner Q) (ω : HB d J) (G₁ : Finset (MkB d J)) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
    (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : t ∈ Ti Q J c.1.1) :
    Glue J Q ω.1 (Il G c t) (glu Q G (extC Q ω.1 G₁) c t) := by
  classical
  refine ⟨ω.2,⟨acs (extC Q ω.1 G₁).2.2.1,unique (Rok_ext Q ω G₁).can,fun a => ext_acs rfl,?_⟩,?_⟩
  · unfold glu Il
    rw [List.append_assoc]
    congr 1
    funext x
    rw [if_neg (i.no_seam x)]
    exact if_neg (i.no_seam x)
  · intro a ha
    refine ⟨Il_in hG c ht.2 ha,?_⟩
    rcases List.mem_append.1 ha with m|m
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.1 m
      exact ht.1.1 j
    · obtain ⟨z,_,q⟩ := mem_unB.1 m
      cases z with
      | ps x j => cases q
      | ed c n b => cases q
      | un x u l m s => have := Option.some.inj q; subst this; exact u.2

lemma kin_iff (i : A.Inner Q) (ω : HB d J) (G₁ : Finset (MkB d J)) (γ : Hs d) :
    Kin Q J (extC Q ω.1 G₁).1 (extC Q ω.1 G₁).2.1 γ ↔ Fits J Q ω.1 γ := by
  have w0 : ∀ x, inS Q x → (extC Q ω.1 G₁).1 x = vl ω.1 x Q.t0 := fun x hx =>
    (if_pos hx).trans (by rw [i.md_start])
  have w1 : ∀ x, inS Q x → (extC Q ω.1 G₁).2.1 x = vm ω.1 x Q.t1 := fun x hx =>
    (if_pos hx).trans (by rw [i.md_stop])
  constructor
  · rintro ⟨a,b,_⟩
    refine ⟨a,fun x hx => ?_,fun x hx => ?_⟩
    · rw [← w0 x hx,← (b x hx).1,i.md_start]
    · rw [← w1 x hx,← (b x hx).2,i.md_stop]
  · intro f
    refine ⟨f.cons,fun x hx => ⟨?_,?_⟩,fun x s => absurd s (i.no_seam x)⟩
    · rw [w0 x hx,i.md_start,f.lo x hx]
    · rw [w1 x hx,i.md_stop,f.hi x hx]

lemma slide_mem (i : A.Inner Q) (B : Tile e K L) {n : ℕ} {t : Fin n → ℝ} (ht : t ∈ Ti Q J n) :
    (fun k => t k + (A.t.off B.t:ℝ)) ∈ Ti (A.box B Q) K n := by
  have h : ∀ k, 0 < t k + (A.t.off B.t:ℝ) ∧ t k + (A.t.off B.t:ℝ) < K := fun k => by
    have := (i.in_time' (ht.1.1 k)).1 (ht.2 k)
    exact i.slide_dom B ⟨this.1.le,this.2.le⟩
  exact ⟨⟨h,fun _ _ l => by have := ht.1.2 l; dsimp only; linarith⟩,
    fun k => (i.time_map B (ht.1.1 k) (h k)).2 (ht.2 k)⟩

lemma slide_mem' (i : A.Inner Q) (B : Tile e K L) {n : ℕ} {t : Fin n → ℝ}
    (ht : t ∈ Ti (A.box B Q) K n) : (fun k => t k + (B.t.off A.t:ℝ)) ∈ Ti Q J n := by
  have := slide_mem (i.shifted B) A ht
  rwa [box_back] at this

/-- shift of the ordered free times -/
def slideT (i : A.Inner Q) (B : Tile e K L) (n : ℕ) : Ti Q J n ≃ᵐ Ti (A.box B Q) K n where
  toFun t := ⟨_,slide_mem i B t.2⟩
  invFun t := ⟨_,slide_mem' i B t.2⟩
  left_inv t := Subtype.ext (funext fun k => t_back A B _)
  right_inv t := Subtype.ext (funext fun k => t_back B A _)
  measurable_toFun := Measurable.subtype_mk (measurable_pi_lambda _ fun k =>
    ((measurable_pi_apply k).comp measurable_subtype_coe).add_const _)
  measurable_invFun := Measurable.subtype_mk (measurable_pi_lambda _ fun k =>
    ((measurable_pi_apply k).comp measurable_subtype_coe).add_const _)

lemma dens {α β : Type} [MeasurableSpace α] [MeasurableSpace β] (φ : α ≃ᵐ β) {μ : Measure α}
    {ν : Measure β} (h : μ.map φ = ν) {f : α → ℝ≥0∞} {f' : β → ℝ≥0∞} (hf : ∀ a, f a = f' (φ a)) :
    ν.withDensity f' = (μ.withDensity f).map φ := by
  subst h
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply φ.measurable hs,withDensity_apply _ (φ.measurable hs),
    withDensity_apply _ hs,MeasurableEquiv.restrict_map,lintegral_map_equiv]
  exact lintegral_congr fun t => (hf t).symm

lemma slide_vol (i : A.Inner Q) (B : Tile e K L) (n : ℕ) :
    ((volume : Measure (Fin n → ℝ)).comap Subtype.val).map (slideT i B n) =
      (volume : Measure (Fin n → ℝ)).comap (Subtype.val : Ti (A.box B Q) K n → _) := by
  let v : Fin n → ℝ := fun _ => (A.t.off B.t:ℝ)
  have m₁ := MeasurableEmbedding.subtype_coe (Ti_meas (J:=J) Q n)
  have m₂ := MeasurableEmbedding.subtype_coe (Ti_meas (J:=K) (A.box B Q) n)
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply (slideT i B n).measurable hs,m₁.comap_apply,m₂.comap_apply]
  have e : (Subtype.val : Ti (A.box B Q) K n → _) '' s =
      (fun x => x + v) '' ((Subtype.val : Ti Q J n → _) '' ((slideT i B n) ⁻¹' s)) := by
    rw [Set.image_image]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      refine ⟨(slideT i B n).symm y,by simpa using hy,?_⟩
      exact congrArg Subtype.val ((slideT i B n).apply_symm_apply y)
    · rintro ⟨y,hy,rfl⟩
      exact ⟨_,hy,rfl⟩
  rw [e,Set.image_add_right,measure_preimage_add_right]

section
variable (r : A.Rel B X ω.1 ω'.1) (q : A.CR B Q Q') (s : cls' Q ⊆ X) (m : A.MR B G G')
  (hG : ∀ z ∈ G, 0 < dep Q z.cell)
include r q s m hG

lemma deep_back : ∀ z ∈ G', 0 < dep Q' z.cell := by
  intro z hz
  obtain ⟨y,hy,e⟩ := m.back z hz
  have c : y.cell = (B.gate A).phi z.cell := congrArg Prod.fst e
  have := hG y hy
  rw [c] at this
  have k := q.symm.1.depth A (mem.1 (m.win' z hz)).wide
  rw [← q.symm.2.2] at k
  rwa [k] at this

/-- the pasted pair -/
lemma pasted (c : Lin Q J d) {t : Fin c.1.1 → ℝ} (ht : t ∈ Ti Q J c.1.1) (c' : Lin Q' K e)
    {t' : Fin c'.1.1 → ℝ} (ht' : t' ∈ Ti Q' K c'.1.1)
    (p : (lf c'.1.2.2 t') = (lf c.1.2.2 t).map (A.tick B)) :
    A.Match B Q Q' X ω.1 ω'.1 (Il G c t) (Il G' c' t') (glu Q G (extC Q ω.1 G₁) c t)
      (glu Q' G' (extC Q' ω'.1 G₂) c' t') where
  cr := q
  sub := s
  rel := r
  gl := glued q.1 ω G₁ hG c ht
  gl' := glued q.symm.1 ω' G₂ (deep_back r q s m hG) c' ht'
  perm := by
    unfold Il
    rw [List.map_append]
    exact (List.Perm.of_eq p).append m.perm

theorem kernel (P : Params) (g : ℝ) (G₁ : Finset (MkB d J)) (G₂ : Finset (MkB e K))
    {F : HB d J → ℂ} {F' : HB e K → ℂ} (hF : ∀ γ γ', A.Rel B X γ.1 γ'.1 → F γ = F' γ') :
    ∫ γ, F γ ∂kerC P g Q G (extC Q ω.1 G₁) = ∫ γ, F' γ ∂kerC P g Q' G' (extC Q' ω'.1 G₂) := by
  classical
  obtain ⟨i,w,rfl⟩ := q
  have q : A.CR B Q (A.box B Q) := ⟨i,w,rfl⟩
  let H : Hs d → ℂ := Function.extend Subtype.val F 0
  let H' : Hs e → ℂ := Function.extend Subtype.val F' 0
  have eH : ∀ γ : HB d J, H γ.1 = F γ := fun γ => Subtype.val_injective.extend_apply F 0 γ
  have eH' : ∀ γ : HB e K, H' γ.1 = F' γ := fun γ => Subtype.val_injective.extend_apply F' 0 γ
  have k₁ : ∫ γ, F γ ∂kerC P g Q G (extC Q ω.1 G₁) = ∫ γ, H γ ∂(kerC P g Q G (extC Q ω.1 G₁)).map Subtype.val := by
    rw [FH.PD.val_emb.integral_map]; simp only [eH]
  have k₂ : ∫ γ, F' γ ∂kerC P g (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂) =
      ∫ γ, H' γ ∂(kerC P g (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂)).map Subtype.val := by
    rw [FH.PD.val_emb.integral_map]; simp only [eH']
  rw [k₁,k₂,Arb.ker_sum P g (Rok_ext Q ω G₁),Arb.ker_sum P g (Rok_ext _ ω' G₂)]
  -- reindex the labels on the second torus
  let σ : Lin Q J d ≃ Lin (A.box B Q) K e := Equiv.ofBijective _ ⟨i.lab_inj B,i.lab_onto B⟩
  rw [← Measure.sum_comp_equiv σ]
  have mt : ∀ (c : Lin Q J d) (t : Ti Q J c.1.1),
      A.Match B Q (A.box B Q) X ω.1 ω'.1 (Il G c t.1) (Il G' (i.lab B c) (slideT i B c.1.1 t).1)
        (glu Q G (extC Q ω.1 G₁) c t.1)
        (glu (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂) (i.lab B c) (slideT i B c.1.1 t).1) := by
    intro c t
    refine pasted r q s m hG c t.2 (i.lab B c) (slideT i B c.1.1 t).2 ?_
    unfold lf
    rw [List.map_ofFn]; rfl
  have kf : ∀ (c : Lin Q J d) (t : Ti Q J c.1.1),
      Kf P g Q 1 (extC Q ω.1 G₁) (glu Q G (extC Q ω.1 G₁) c t.1) =
      Kf P g (A.box B Q) 1 (extC (A.box B Q) ω'.1 G₂)
        (glu (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂) (i.lab B c) (slideT i B c.1.1 t).1) := by
    intro c t
    have u := mt c t
    unfold Kf
    rw [kin_iff i,kin_iff (i.shifted B)]
    by_cases h : Can J (glu Q G (extC Q ω.1 G₁) c t.1) ∧ Fits J Q ω.1 (glu Q G (extC Q ω.1 G₁) c t.1)
    · have c' := u.can h.1
      rw [if_pos h,if_pos ⟨c',u.fits h.1 c' h.2⟩,weight_eq (u.relate h.1 h.2) q s h.1 c' P g]
      rfl
    · rw [if_neg h,if_neg fun h' => h ⟨u.symm.can h'.1,u.symm.fits h'.1 (u.symm.can h'.1) h'.2⟩]
  have dn : ∀ c : Lin Q J d, Arb.den P g (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂) (i.lab B c) =
      (Arb.den P g Q G (extC Q ω.1 G₁) c).map (slideT i B c.1.1) := by
    intro c
    exact dens (slideT i B c.1.1) (slide_vol i B c.1.1) (kf c)
  have im : ∀ c : Lin Q J d,
      (Arb.den P g (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂) (σ c)).map
        (fun t => glu (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂) (σ c) t.1) =
      (Arb.den P g Q G (extC Q ω.1 G₁) c).map
        (fun t => glu (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂) (i.lab B c) (slideT i B c.1.1 t).1) := by
    intro c
    change (Arb.den P g (A.box B Q) G' (extC (A.box B Q) ω'.1 G₂) (i.lab B c)).map _ = _
    rw [dn c]
    exact Measure.map_map (Arb.emb (A.box B Q) G' _ (i.lab B c)).measurable (slideT i B c.1.1).measurable
  refine Eq.trans ?_ (congrArg (fun μ => ∫ γ, H' γ ∂Measure.sum μ) (funext im)).symm
  refine Arb.eq (fun c => Arb.emb Q G _ c)
    (fun c => (Arb.emb (A.box B Q) G' _ (i.lab B c)).comp (slideT i B c.1.1).measurableEmbedding) ?_
  intro c
  refine (ae_withDensity_iff (Arb.kf_meas P g c)).2 (Filter.Eventually.of_forall fun t nz => ?_)
  unfold Kf at nz
  have h := (Classical.not_not.1 fun h => nz (if_neg h))
  have h : Can J _ ∧ Fits J Q ω.1 _ := ⟨h.1,(kin_iff i ω G₁ _).1 h.2⟩
  have u := mt c t
  have := hF ⟨_,h.1⟩ ⟨_,u.can h.1⟩ (u.relate h.1 h.2)
  rw [← eH,← eH'] at this
  exact this
end
end Tile
#print axioms Tile.kernel
end FH.CT

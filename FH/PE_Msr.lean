/-
FH.PE_Msr: **(2) times**: "The integral over ordered times of all vertices is the sum over interleavings of the products of ordered simplices of the components. Coincidences have measure zero." The tagged reference measure `rfQ` on `GG` goes to `ref` on the configurations with footprint `⋃ Z i` under `be`, and to the product of the `ref` on the families under `al` (`map_be`, `map_al`); hence `shuffle`.
The factor `1/n!` is in FH.PE_Cnt. No axioms, no `sorry`.
-/
import FH.PE_Cfg
import FH.PC_A10
import FH.PD_Mes
open MeasureTheory FH.AR
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PE
open FH.PC (ref_ap mk_me)
section
variable {S : Type} [Fintype S] [LinearOrder S] {Y : Sys S} {N : ℕ}
lemma sg_meas {A B : Type} {X : A → Type} [∀ a, MeasurableSpace (X a)] [MeasurableSpace B] {f : (Σ a, X a) → B} (h : ∀ a, Measurable fun u => f ⟨a, u⟩) : Measurable f :=
  fun s hs => MeasurableSpace.measurableSet_iInf.2 fun a => h a hs
lemma sg_set {A : Type} {X : A → Type} [∀ a, MeasurableSpace (X a)] {s : Set (Σ a, X a)} (h : ∀ a, MeasurableSet {u | (⟨a, u⟩ : Σ a, X a) ∈ s}) : MeasurableSet s := MeasurableSpace.measurableSet_iInf.2 fun a => h a
lemma mk_m {A : Type} {X : A → Type} [∀ a, MeasurableSpace (X a)] (a : A) : Measurable (Sigma.mk (β := X) a) := fun _ hs => MeasurableSpace.measurableSet_iInf.1 hs a
variable (Y N) in
/-- tagged reference measure -/
def rfQ (J : ℝ) : Measure (OQ Y N) := Measure.sum fun q : QQ Y N => ((volume : Measure (Fin q.1 → ℝ)).restrict (Simp q.1 J)).map (Sigma.mk q)
lemma rfQ_ap (J : ℝ) (s : Set (OQ Y N)) (hs : MeasurableSet s) : rfQ Y N J s = ∑' q, (volume.restrict (Simp q.1 J)) (Sigma.mk (β := fun q : QQ Y N => Fin q.1 → ℝ) q ⁻¹' s) := by
  unfold rfQ; rw [Measure.sum_apply _ hs]; exact tsum_congr fun q => Measure.map_apply (mk_m q) hs
/-- images under a map that is injective on `G` and keeps the volume of every piece -/
theorem gen {W : Type} [MeasurableSpace W] (μ : Measure W) {f : OQ Y N → W} (hf : Measurable f) {J : ℝ} {G : Set (OQ Y N)} (hG : MeasurableSet G) (hs : ∀ ω ∈ G, ω.2 ∈ Simp ω.1.1 J)
    (key : ∀ (q : QQ Y N) (B : Set (Fin q.1 → ℝ)), MeasurableSet B → B ⊆ Simp q.1 J → μ ((fun u => f ⟨q, u⟩) '' B) = volume B ∧ MeasurableSet ((fun u => f ⟨q, u⟩) '' B))
    (inj : Set.InjOn f G) {T : Set W} (cov : ∀ᵐ y ∂μ, y ∈ T ↔ y ∈ f '' G) : ((rfQ Y N J).restrict G).map f = μ.restrict T := by
  ext E hE
  rw [Measure.map_apply hf hE, Measure.restrict_apply (hf hE), Measure.restrict_apply hE, rfQ_ap J _ ((hf hE).inter hG)]
  let B : ∀ q : QQ Y N, Set (Fin q.1 → ℝ) := fun q => Sigma.mk (β := fun q : QQ Y N => Fin q.1 → ℝ) q ⁻¹' (f ⁻¹' E ∩ G)
  have mB : ∀ q, MeasurableSet (B q) := fun q => mk_m q ((hf hE).inter hG)
  have sB : ∀ q, B q ⊆ Simp q.1 J := fun q u hu => hs _ hu.2
  have e1 : ∀ q, (volume.restrict (Simp q.1 J)) (B q) = μ ((fun u => f ⟨q, u⟩) '' B q) := fun q => by
    rw [(key q (B q) (mB q) (sB q)).1, Measure.restrict_apply (mB q), Set.inter_eq_left.2 (sB q)]
  refine (tsum_congr e1).trans ?_
  rw [← measure_iUnion (fun q q' n => ?_) fun q => (key q (B q) (mB q) (sB q)).2]
  · refine measure_congr ?_
    filter_upwards [cov] with y hy
    refine propext ?_
    show y ∈ (⋃ q, _) ↔ y ∈ E ∩ T
    rw [Set.mem_inter_iff, hy, Set.mem_iUnion]
    constructor
    · rintro ⟨q, u, hu, rfl⟩; exact ⟨hu.1, _, hu.2, rfl⟩
    · rintro ⟨h1, ⟨q, u⟩, h2, rfl⟩; exact ⟨q, u, ⟨h1, h2⟩, rfl⟩
  · refine Set.disjoint_left.2 ?_
    rintro y ⟨u, hu, rfl⟩ ⟨u', hu', e⟩
    exact n (congrArg Sigma.fst (inj hu'.2 hu.2 e)).symm
/-! ## the merged configuration -/
lemma be_meas : Measurable (be : OQ Y N → Y.Ω) := sg_meas fun q => mk_m (X := fun c : Y.Disc => Fin c.1 → ℝ) (⟨q.1, fun k => (q.2.1 k).1, mη q.2.2⟩ : Y.Disc)
lemma ref_im (J : ℝ) (c : Y.Disc) (B : Set (Fin c.1 → ℝ)) (hB : MeasurableSet B) (hs : B ⊆ Simp c.1 J) : Y.ref J (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c '' B) = volume B ∧ MeasurableSet (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c '' B) := by
  have m := (FH.PA.emb_mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c).measurableSet_image.2 hB
  refine ⟨?_, m⟩
  rw [ref_ap Y J _ m, tsum_eq_single c, Set.preimage_image_eq _ sigma_mk_injective, Measure.restrict_apply hB, Set.inter_eq_left.2 hs]
  intro c' n
  have : Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c' ⁻¹' (Sigma.mk c '' B) = ∅ := by
    ext u; simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]; rintro ⟨w, -, e⟩; exact n (congrArg Sigma.fst e).symm
  rw [this, measure_empty]
/-! ## families -/
lemma al_meas : Measurable (al : OQ Y N → Fin N → Y.Ω) := sg_meas fun q => measurable_pi_lambda _ fun i =>
  (mk_m (X := fun c : Y.Disc => Fin c.1 → ℝ) (⟨(lq q i).length, fun j => (q.2.1 ((lq q i).get j)).1, q.2.2 i⟩ : Y.Disc)).comp (measurable_pi_lambda _ fun j => measurable_pi_apply (X := fun _ : Fin q.1 => ℝ) ((lq q i).get j))
section fam
variable (J : ℝ) (c : Fin N → Y.Disc)
abbrev Mk (w : ∀ i, Fin (c i).1 → ℝ) : Fin N → Y.Ω := fun i => ⟨c i, w i⟩
abbrev Rg : Set (Fin N → Y.Ω) := Set.univ.pi fun i => {ω : Y.Ω | ω.1 = c i}
lemma Mk_range : Set.range (Mk c) = Rg c := by
  ext ωs; constructor
  · rintro ⟨w, rfl⟩ i _; exact rfl
  · intro h
    have h' : ∀ i, ∃ w : Fin (c i).1 → ℝ, (⟨c i, w⟩ : Y.Ω) = ωs i := fun i => by
      have e : (ωs i).1 = c i := h i trivial
      refine ⟨e ▸ (ωs i).2, ?_⟩
      generalize ωs i = ω at e ⊢
      obtain ⟨c', w⟩ := ω; dsimp only at e; subst e; rfl
    choose w hw using h'; exact ⟨w, funext hw⟩
lemma Rg_meas : MeasurableSet (Rg c) := MeasurableSet.univ_pi fun i => FH.PC.fib_meas Y (c i)
lemma Mk_emb : MeasurableEmbedding (Mk c) := by
  have g := fun i => (FH.PA.emb_mk (β := fun c : Y.Disc => Fin c.1 → ℝ) (c i)).exists_measurable_extend (g := id) measurable_id fun _ => ⟨fun _ => 0⟩
  choose g h1 h2 using g
  refine MeasurableEmbedding.of_measurable_inverse (g := fun ωs i => g i (ωs i)) (measurable_pi_lambda _ fun i => (mk_m (X := fun c : Y.Disc => Fin c.1 → ℝ) (c i)).comp (measurable_pi_apply i)) (by rw [Mk_range]; exact Rg_meas c)
    (measurable_pi_lambda _ fun i => (h1 i).comp (measurable_pi_apply i)) fun w => funext fun i => congrFun (h2 i) (w i)
lemma ref_fib (c : Y.Disc) : ((volume : Measure (Fin c.1 → ℝ)).restrict (Simp c.1 J)).map (Sigma.mk c) = (Y.ref J).restrict {ω | ω.1 = c} := by
  ext E hE
  rw [Measure.map_apply (mk_m c) hE, Measure.restrict_apply hE, ref_ap Y J _ (hE.inter (FH.PC.fib_meas Y c)), tsum_eq_single c]
  · congr 1; ext u; simp
  · intro c' n
    have : Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) c' ⁻¹' (E ∩ {ω | ω.1 = c}) = ∅ := by ext u; simp [n]
    rw [this, measure_empty]
lemma Mk_map : (Measure.pi fun i => (volume : Measure (Fin (c i).1 → ℝ)).restrict (Simp (c i).1 J)).map (Mk c) = (Measure.pi fun _ : Fin N => Y.ref J).restrict (Rg c) := by
  haveI : ∀ i, SigmaFinite (((volume : Measure (Fin (c i).1 → ℝ)).restrict (Simp (c i).1 J)).map (Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) (c i))) := fun i => by rw [ref_fib]; infer_instance
  rw [Measure.restrict_pi_pi]
  refine (Measure.pi_map_pi (f := fun i => Sigma.mk (β := fun c : Y.Disc => Fin c.1 → ℝ) (c i)) fun i => (mk_m (c i)).aemeasurable).trans ?_
  congr 1; funext i; exact ref_fib J (c i)
lemma Mk_im {B : Set (∀ i, Fin (c i).1 → ℝ)} (hB : MeasurableSet B) (hs : ∀ w ∈ B, ∀ i, w i ∈ Simp (c i).1 J) :
    (Measure.pi fun _ : Fin N => Y.ref J) (Mk c '' B) = (Measure.pi fun i => (volume : Measure (Fin (c i).1 → ℝ))) B := by
  have e := Mk_emb c
  have s : Mk c '' B ⊆ Rg c := by rw [← Mk_range]; exact Set.image_subset_range _ _
  rw [← Measure.restrict_eq_self _ s, ← Mk_map, e.map_apply, Set.preimage_image_eq _ e.injective, ← Measure.restrict_pi_pi, Measure.restrict_apply hB, Set.inter_eq_left.2 (show B ⊆ Set.univ.pi fun i => Simp (c i).1 J from fun w hw i _ => hs w hw i)]
/-- relabelling of coordinates -/
lemma vol_U {m : ℕ} {l : Fin N → ℕ} (e : (Σ i, Fin (l i)) ≃ Fin m) : Measurable (fun (w : ∀ i, Fin (l i) → ℝ) (k : Fin m) => w (e.symm k).1 (e.symm k).2) ∧
    (Measure.pi fun i => (volume : Measure (Fin (l i) → ℝ))).map (fun (w : ∀ i, Fin (l i) → ℝ) (k : Fin m) => w (e.symm k).1 (e.symm k).2) = volume := by
  have m1 : Measurable (fun (w : ∀ i, Fin (l i) → ℝ) (k : Fin m) => w (e.symm k).1 (e.symm k).2) := measurable_pi_lambda _ fun k => (measurable_pi_apply _).comp (measurable_pi_apply (e.symm k).1)
  refine ⟨m1, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply m1 (MeasurableSet.univ_pi hs)]
  have p : (fun (w : ∀ i, Fin (l i) → ℝ) (k : Fin m) => w (e.symm k).1 (e.symm k).2) ⁻¹' Set.univ.pi s = Set.univ.pi fun i => Set.univ.pi fun j => s (e ⟨i, j⟩) := by
    ext w; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h i j; have := h (e ⟨i, j⟩); rwa [e.symm_apply_apply] at this
    · intro h k; have := h (e.symm k).1 (e.symm k).2; rwa [Sigma.eta, e.apply_symm_apply] at this
  rw [p, Measure.pi_pi]; simp only [volume_pi_pi]
  rw [← e.prod_comp, Fintype.prod_sigma]
end fam
lemma lq_mem (q : QQ Y N) (i : Fin N) (k : Fin q.1) : k ∈ lq q i ↔ (q.2.1 k).2 = i := by unfold lq; simp
lemma lq_nd (q : QQ Y N) (i : Fin N) : (lq q i).Nodup := (List.nodup_finRange _).filter _
/-- the vertices are distributed over the components -/
def eq0 (q : QQ Y N) : (Σ i, Fin (lq q i).length) ≃ Fin q.1 := Equiv.ofBijective (fun p => (lq q p.1).get p.2) (by
  constructor
  · rintro ⟨i, a⟩ ⟨j, b⟩ (h : (lq q i).get a = (lq q j).get b)
    have h1 := (lq_mem q i _).1 (List.get_mem _ a); have h2 := (lq_mem q j _).1 (List.get_mem _ b)
    rw [h, h2] at h1; subst h1
    rw [List.nodup_iff_injective_get.1 (lq_nd q _) h]
  · intro k
    obtain ⟨a, h⟩ := List.mem_iff_get.1 ((lq_mem q _ k).2 rfl); exact ⟨⟨_, a⟩, h⟩)
lemma al_key (J : ℝ) (q : QQ Y N) (B : Set (Fin q.1 → ℝ)) (hB : MeasurableSet B) (hs : B ⊆ Simp q.1 J) :
    (Measure.pi fun _ : Fin N => Y.ref J) ((fun u => al (⟨q, u⟩ : OQ Y N)) '' B) = volume B ∧ MeasurableSet ((fun u => al (⟨q, u⟩ : OQ Y N)) '' B) := by
  let c : Fin N → Y.Disc := fun i => ⟨(lq q i).length, fun j => (q.2.1 ((lq q i).get j)).1, q.2.2 i⟩
  obtain ⟨m1, m2⟩ := vol_U (l := fun i => (lq q i).length) (eq0 q)
  set U := fun (w : ∀ i, Fin (lq q i).length → ℝ) (k : Fin q.1) => w ((eq0 q).symm k).1 ((eq0 q).symm k).2 with hU
  have e0 : ∀ i j, (eq0 q) ⟨i, j⟩ = (lq q i).get j := fun i j => rfl
  have im : (fun u => al (⟨q, u⟩ : OQ Y N)) '' B = Mk c '' (U ⁻¹' B) := by
    ext ωs; constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨fun i j => u ((lq q i).get j), ?_, rfl⟩
      have : U (fun i j => u ((lq q i).get j)) = u := funext fun k => by
        show u ((lq q ((eq0 q).symm k).1).get ((eq0 q).symm k).2) = u k
        rw [← e0, Sigma.eta, Equiv.apply_symm_apply]
      show U (fun i j => u ((lq q i).get j)) ∈ B; rw [this]; exact hu
    · rintro ⟨w, hw, rfl⟩
      refine ⟨U w, hw, ?_⟩
      have : (fun i j => U w ((lq q i).get j)) = w := funext fun i => funext fun j => by
        show w ((eq0 q).symm ((lq q i).get j)).1 ((eq0 q).symm ((lq q i).get j)).2 = w i j
        rw [← e0, Equiv.symm_apply_apply]
      show Mk c (fun i j => U w ((lq q i).get j)) = Mk c w; rw [this]
  have mo : ∀ i, StrictMono fun j => (lq q i).get j := fun i a b h => by
    have : (lq q i).Pairwise (· < ·) := (List.pairwise_lt_finRange q.1).sublist List.filter_sublist
    exact List.pairwise_iff_get.1 this a b h
  rw [im]
  refine ⟨?_, (Mk_emb c).measurableSet_image.2 (m1 hB)⟩
  rw [Mk_im J c (m1 hB) fun w hw i => ?_, ← m2, Measure.map_apply m1 hB]
  have h := hs hw
  have : ∀ j, w i j = U w ((lq q i).get j) := fun j => by
    show _ = w ((eq0 q).symm ((lq q i).get j)).1 ((eq0 q).symm ((lq q i).get j)).2; rw [← e0, Equiv.symm_apply_apply]
  refine ⟨fun j => ?_, fun j k l => ?_⟩
  · show 0 < w i j ∧ w i j < J; rw [this]; exact h.1 _
  · show w i j < w i k; rw [this, this]; exact h.2 (mo i l)
lemma hyp0 {m : ℕ} {a b : Fin m} (n : a ≠ b) : (volume : Measure (Fin m → ℝ)) {z | z a = z b} = 0 := by
  classical
  -- integrate over the coordinate `a` first
  obtain ⟨m, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := a.2; omega⟩
  have mp := volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) a
  obtain ⟨b', hb⟩ := Fin.exists_succAbove_eq n.symm
  have e : {z : Fin (m+1) → ℝ | z a = z b} = (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) a) ⁻¹' {p | p.1 = p.2 b'} := by
    ext z; show z a = z b ↔ z a = z (a.succAbove b'); rw [hb]
  have me : MeasurableSet {p : ℝ × (Fin m → ℝ) | p.1 = p.2 b'} := measurableSet_eq_fun measurable_fst ((measurable_pi_apply b').comp measurable_snd)
  rw [e, mp.measure_preimage me.nullMeasurableSet]
  refine (Measure.measure_prod_null me).2 (Filter.Eventually.of_forall fun x => ?_)
  have h := FH.PD.hit_null m x
  rw [ae_iff] at h
  exact measure_mono_null (fun u hu => by show ¬ ∀ i, u i ≠ x; exact fun q => q b' (show x = u b' from hu).symm) h
/-- coincidences have measure zero -/
lemma dist_ae (J : ℝ) : ∀ᵐ ωs ∂(Measure.pi fun _ : Fin N => Y.ref J), ∀ i j (k : Fin (ωs i).1.1) (l : Fin (ωs j).1.1), i ≠ j → (ωs i).2 k ≠ (ωs j).2 l := by
  have cov : (⋃ c : Fin N → Y.Disc, Rg c) = Set.univ := Set.eq_univ_of_forall fun ωs => Set.mem_iUnion.2 ⟨fun i => (ωs i).1, fun i _ => rfl⟩
  rw [← Measure.restrict_univ (μ := Measure.pi fun _ : Fin N => Y.ref J), ← cov, ae_restrict_iUnion_iff]
  intro c
  rw [← Mk_map, (Mk_emb c).ae_map_iff]
  simp only [ae_all_iff]
  intro i j k l n
  rw [← Measure.restrict_pi_pi]
  refine ae_restrict_of_ae ?_
  let e := Fintype.equivFin (Σ i, Fin (c i).1)
  obtain ⟨m1, m2⟩ := vol_U (l := fun i => (c i).1) e
  have z := hyp0 (a := e ⟨i, k⟩) (b := e ⟨j, l⟩) fun h => n (congrArg Sigma.fst (e.injective h))
  rw [← m2, Measure.map_apply m1 (measurableSet_eq_fun (measurable_pi_apply _) (measurable_pi_apply _))] at z
  rw [ae_iff]; refine measure_mono_null (fun w hw => ?_) z
  have hw : w i k = w j l := not_not.1 hw
  show w (e.symm (e ⟨i, k⟩)).1 (e.symm (e ⟨i, k⟩)).2 = w (e.symm (e ⟨j, l⟩)).1 (e.symm (e ⟨j, l⟩)).2
  rw [e.symm_apply_apply, e.symm_apply_apply]; exact hw
/-! ## the two sides -/
variable {nbr : S → S → Prop} {J : ℕ} {Z : Fin N → Finset (S × Fin J)}
lemma SS_meas (Z : Finset (S × Fin J)) : MeasurableSet (SS (Y := Y) nbr Z) := by
  refine MeasurableSet.inter (s₁ := {ω : Y.Ω | ω.2 ∈ Simp ω.1.1 J}) (sg_set fun c => simp_meas _ _) (MeasurableSet.inter (s₁ := {ω : Y.Ω | Valid true ω ∧ foot 1 J ω = Z}) (FH.PC.foot_meas J Z) (sg_set fun c => MeasurableSet.const (∀ k, CnX nbr (Y.X (c.2.1 k).1))))
lemma GG_meas : MeasurableSet (GG (Y := Y) nbr Z) := by
  refine MeasurableSet.inter (s₁ := {ω : OQ Y N | ω.2 ∈ Simp ω.1.1 J}) (sg_set fun c => simp_meas _ _) ?_
  have : {ω : OQ Y N | ∀ i, al ω i ∈ SS nbr (Z i)} = ⋂ i, (fun ω => al ω i) ⁻¹' SS nbr (Z i) := by ext ω; simp
  show MeasurableSet {ω : OQ Y N | ∀ i, al ω i ∈ SS nbr (Z i)}
  rw [this]; exact MeasurableSet.iInter fun i => (measurable_pi_iff.1 al_meas i) (SS_meas (Z i))
theorem map_be (hJ : 0 < J) (hZ : Apt nbr Z) : ((rfQ Y N J).restrict (GG nbr Z)).map be = (Y.ref J).restrict (SS nbr (Finset.univ.biUnion Z)) :=
  gen _ be_meas GG_meas (fun ω h => h.1) (fun q B hB hs => ref_im J (⟨q.1, fun k => (q.2.1 k).1, mη q.2.2⟩ : Y.Disc) B hB hs) (fun ω h ω' h' e => be_inj hJ hZ h h' e)
    (Filter.Eventually.of_forall fun ω => ⟨fun h => (be_surj hJ hZ h).imp fun ω' h => h, fun ⟨ω', h, e⟩ => e ▸ (be_mem hJ hZ h).1⟩)
theorem map_al : ((rfQ Y N J).restrict (GG nbr Z)).map al = (Measure.pi fun _ : Fin N => Y.ref J).restrict (Set.univ.pi fun i => SS nbr (Z i)) := by
  refine gen _ al_meas GG_meas (fun ω h => h.1) (al_key (J:ℝ)) (fun ω h ω' h' e => al_inj h.1 h'.1 e) ?_
  filter_upwards [dist_ae (Y := Y) (N := N) (J:ℝ)] with ωs hd
  constructor
  · intro h
    obtain ⟨ω, h1, rfl⟩ := al_surj (fun i => (h i trivial).1) fun i j k l n => hd i j k l n
    exact ⟨ω, ⟨h1, fun i => h i trivial⟩, rfl⟩
  · rintro ⟨ω, h, rfl⟩ i _; exact h.2 i
/-- **(2)** the integral over the merged configurations is the integral over the families -/
theorem shuffle (hJ : 0 < J) (hZ : Apt nbr Z) {Φ : Y.Ω → ℂ} {Ψ : (Fin N → Y.Ω) → ℂ} (hΦ : AEStronglyMeasurable Φ ((Y.ref J).restrict (SS nbr (Finset.univ.biUnion Z)))) (h : ∀ ω ∈ GG nbr Z, Ψ (al ω) = Φ (be ω)) :
    ∫ ω in SS nbr (Finset.univ.biUnion Z), Φ ω ∂Y.ref J = ∫ ωs, Ψ ωs ∂Measure.pi fun i => (Y.ref J).restrict (SS nbr (Z i)) := by
  have mG := GG_meas (Y := Y) (nbr := nbr) (Z := Z)
  rw [← map_be hJ hZ] at hΦ
  have h1 : AEStronglyMeasurable (fun ω => Φ (be ω)) ((rfQ Y N J).restrict (GG nbr Z)) := hΦ.comp_measurable be_meas
  rw [← map_be hJ hZ, integral_map be_meas.aemeasurable hΦ, ← Measure.restrict_pi_pi, ← map_al]
  have vE := MeasurableEmbedding.subtype_coe mG
  have aE : MeasurableEmbedding fun ω : GG (Y := Y) nbr Z => al ω.1 := by
    refine ⟨fun a b e => Subtype.ext (al_inj a.2.1 b.2.1 e), al_meas.comp measurable_subtype_coe, fun {s} hs => ?_⟩
    have ms := vE.measurableSet_image.2 hs
    have : (fun ω : GG (Y := Y) nbr Z => al ω.1) '' s = ⋃ q : QQ Y N, (fun u => al (⟨q, u⟩ : OQ Y N)) '' (Sigma.mk (β := fun q : QQ Y N => Fin q.1 → ℝ) q ⁻¹' (Subtype.val '' s)) := by
      ext y; rw [Set.mem_iUnion]; constructor
      · rintro ⟨⟨⟨q, u⟩, hω⟩, h, rfl⟩; exact ⟨q, u, ⟨_, h, rfl⟩, rfl⟩
      · rintro ⟨q, u, ⟨ω, h, e⟩, rfl⟩; exact ⟨ω, h, by dsimp only; rw [e]⟩
    rw [this]
    refine MeasurableSet.iUnion fun q => (al_key (J:ℝ) q _ (mk_m q ms) fun u ⟨ω, _, e⟩ => ?_).2
    have := ω.2.1; rw [e] at this; exact this
  have e1 : (rfQ Y N J).restrict (GG nbr Z) = ((rfQ Y N J).comap Subtype.val).map (Subtype.val : GG (Y := Y) nbr Z → OQ Y N) := (map_comap_subtype_coe mG _).symm
  rw [e1, Measure.map_map al_meas measurable_subtype_coe, vE.integral_map]
  exact (integral_congr_ae (Filter.Eventually.of_forall fun ω : GG (Y := Y) nbr Z => (h ω.1 ω.2).symm)).trans (aE.integral_map _).symm
end
end FH.PE
#print axioms FH.PE.map_be
#print axioms FH.PE.map_al
#print axioms FH.PE.shuffle

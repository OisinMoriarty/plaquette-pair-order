/-
Randomizing the common shift in time makes both parent faces avoid any
prescribed countable set, modulo the period. All trials use the same
already chosen grid convention. Neither their law nor the convention
changes.
-/
import FH.Clip_NP_Lens_Change
import FH.Clip_NP_General_Cut
import FH.R6_Kq
import FH.R6_Geo
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

open FH.RiskH.NP.General FH.RiskH.General Filter Topology
variable {a : Ret g d J} {b : ℕ → Ret g d J} {Y : ℕ → Set ℝ}

theorem clear_m (h : Tᶜ.Countable) :
    MeasurableSet {Q : Box | Clear J Q T} := by
  have m : MeasurableSet T := by simpa using h.measurableSet.compl
  have z := (md_m (J:=J)).comp t0_m
  have u : Measurable fun Q : Box => md J Q.t1 := md_m.comp (t0_m.add len_m)
  exact ((measurableSet_lt measurable_const z).inter (z m)).inter
    ((measurableSet_lt measurable_const u).inter (u m))

theorem shifted (h : Tᶜ.Countable) (a : ℝ) :
    ∀ᵐ t : ℝ, 0 < md J (a+t) ∧ md J (a+t) ∈ T := by
  let D := insert (0:ℝ) Tᶜ
  have hc : D.Countable := h.insert _
  let E := ⋃ j : ℤ, (fun s : ℝ => s-a-J*j) '' D
  have c : E.Countable := Set.countable_iUnion fun _ => hc.image _
  have m : ∀ᵐ t : ℝ, t ∉ E := by
    rw [ae_iff]
    simpa using c.measure_zero volume
  filter_upwards [m] with t ht
  have u : md J (a+t) ∉ D := by
    intro d
    obtain ⟨j,q⟩ := md_ex (J:=J) (a+t)
    exact ht (Set.mem_iUnion.mpr ⟨j,_,d,show md J (a+t)-a-J*j = t from by rw [q];ring⟩)
  refine ⟨lt_of_le_of_ne (md_pos (J:=J) _).1 (fun e => u (Set.mem_insert_iff.mpr (Or.inl e.symm))),?_⟩
  · by_contra ht
    exact u (Set.mem_insert_of_mem _ ht)

theorem raw_ae (h : Tᶜ.Countable) (c : Cv8) (x : FHG.V3) :
    ∀ᵐ p : ℝ × FHG.V3, Clear J (FHG.cand (phs c) x p.1 p.2) T := by
  have m : MeasurableSet {p : ℝ × FHG.V3 | Clear J (FHG.cand (phs c) x p.1 p.2) T} :=
    cand_meas _ _ (clear_m h)
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae m]
  refine Filter.Eventually.of_forall fun s => ?_
  have m' : MeasurableSet {v : FHG.V3 | Clear J (FHG.cand (phs c) x s v) T} := measurable_prodMk_left m
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae m']
  refine Filter.Eventually.of_forall fun i => ?_
  have m'' : MeasurableSet {v : ℝ × ℝ | Clear J (FHG.cand (phs c) x s (i,v)) T} := measurable_prodMk_left m'
  rw [Measure.volume_eq_prod,Measure.ae_prod_iff_ae_ae m'']
  refine Filter.Eventually.of_forall fun j => ?_
  filter_upwards [shifted (J:=J) h (x.2.2-s/2),
      shifted (J:=J) h (x.2.2-s/2+(if 0 < s then s else 1))] with t h₀ h₁
  have e₀ : (FHG.cand (phs c) x s (i,j,t)).t0 = x.2.2-s/2+t := by
    simp [FHG.cand];ring
  have e₁ : (FHG.cand (phs c) x s (i,j,t)).t1 = x.2.2-s/2+(if 0 < s then s else 1)+t := by
    simp [FHG.cand,Box.t1];ring
  unfold Clear
  rw [e₀,e₁]
  exact ⟨h₀,h₁⟩

theorem lawT_clear (h : Tᶜ.Countable) (c : Cv8) (x : FHG.V3) (R : ℝ) :
    ∀ᵐ Q ∂lawT c x R, Clear J Q T := by
  unfold lawT
  rw [ae_map_iff (cand_meas _ _).aemeasurable (clear_m h)]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_of_ae (raw_ae h _ _))

theorem pass (M : PM) (a : M.Pt) (R : ℝ) (n : ℕ) (A : M.Cb → Prop)
    (hp : ∀ v, IsProbabilityMeasure (M.law v a R))
    (hA : ∀ v, ∀ᵐ Q ∂M.law v a R, A Q) :
    ∀ᵐ q ∂M.trLaw a R n, ∀ i, A (q.2 i) := by
  haveI := hp
  have me : ∀ v : M.Conv, Measurable fun Q : Fin n → M.Cb => (v,Q) :=
    fun _ => measurable_const.prodMk measurable_id
  unfold PM.trLaw
  refine Measure.ae_smul_measure ?_ _
  rw [ae_iff, Measure.finset_sum_apply]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [← ae_iff]
  have h : ∀ᵐ Q ∂Measure.pi fun _ : Fin n => M.law v a R, ∀ k, A (Q k) := ae_all_iff.2 fun k => by

    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => M.law v a R) k).ae (hA v)
  rw [ae_iff] at h ⊢
  set N := toMeasurable (Measure.pi fun _ : Fin n => M.law v a R) {Q | ¬ ∀ k, A (Q k)}
  have hN : MeasurableSet N := measurableSet_toMeasurable _ _
  have h0 : (Measure.pi fun _ : Fin n => M.law v a R) N = 0 := by rw [measure_toMeasurable]; exact h
  refine measure_mono_null (t := Prod.snd ⁻¹' N) (fun q hq => subset_toMeasurable _ _ hq) ?_
  rw [Measure.map_apply (me v) (measurable_snd hN)]
  exact h0

theorem trial_clear (P : Params) (hor : Bool) (h : Tᶜ.Countable)
    (x : FHG.V3) (R : ℝ) (n : ℕ) (hR : 3000 ≤ R) (hp : 200*R ≤ min (d:ℝ) J) :
    ∀ᵐ q ∂(model g d J P hor).trLaw x R n, ∀ i, Clear J (q.2 i).1 T := by
  exact pass (model g d J P hor) x R n (fun Q => Clear J Q.1 T) (fun v =>
    (lawC (d:=d) (J:=J) v x hR hp).1) (fun v =>
      Part.ae_val cb_meas (lawT_clear h v x R))

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.trial_clear

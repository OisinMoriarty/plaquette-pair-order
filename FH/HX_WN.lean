/-
FH.HX_WN: the decomposition of a sum/integral over time-ordered labelled lists into the lists with label in a class and the lists with label outside it (shuffle).
General labels `E`. Used for Lemma D.18 and Lemma B.7. No axioms, no `sorry`.
-/
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import FH.HX_WM.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Sort
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.HX.Sh
variable {E : Type}

/-- ordered times in `(a,b)` -/
def Sx (a b : ℝ) (n : ℕ) : Set (Fin n → ℝ) := {ts | StrictMono ts ∧ ∀ i, a < ts i ∧ ts i < b}
def Cb (a b : ℝ) (ι : Type) : Set (ι → ℝ) := {ts | ∀ i, a < ts i ∧ ts i < b}
/-- the labelled points of a family as a multiset -/
def ms {ι : Type} [Fintype ι] (ts : ι → ℝ) (ev : ι → E) : Multiset (ℝ × E) := (Finset.univ : Finset ι).val.map fun i => (ts i, ev i)
theorem ms_equiv {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) (ts : ι → ℝ) (ev : ι → E) : ms (ts ∘ e) (ev ∘ e) = ms ts ev := by
  unfold ms
  rw [show (Finset.univ : Finset ι) = Finset.univ.map e.toEmbedding by simp, Finset.map_val, Multiset.map_map]; rfl
theorem ms_sum {ι κ : Type} [Fintype ι] [Fintype κ] (ts : ι ⊕ κ → ℝ) (ev : ι ⊕ κ → E) : ms ts ev = ms (ts ∘ Sum.inl) (ev ∘ Sum.inl) + ms (ts ∘ Sum.inr) (ev ∘ Sum.inr) := by
  unfold ms
  rw [← Finset.univ_disjSum_univ, Finset.val_disjSum, Multiset.disjSum, Multiset.map_add, Multiset.map_map, Multiset.map_map]; rfl
theorem Cb_meas (a b : ℝ) (ι : Type) [Countable ι] : MeasurableSet (Cb a b ι) := by
  rw [show Cb a b ι = ⋂ i, {ts | a < ts i ∧ ts i < b} by ext; simp [Cb]]
  exact MeasurableSet.iInter fun i => (measurableSet_lt measurable_const (measurable_pi_apply i)).inter (measurableSet_lt (measurable_pi_apply i) measurable_const)
theorem sm_meas (n : ℕ) : MeasurableSet {ts : Fin n → ℝ | StrictMono ts} := by
  rw [show {ts : Fin n → ℝ | StrictMono ts} = ⋂ i, ⋂ j, {ts | i < j → ts i < ts j} by ext; simp only [Set.mem_setOf_eq, Set.mem_iInter]; rfl]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
  by_cases h : i < j
  · simp only [h, true_imp_iff]; exact measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  · simp [h]
theorem Sx_eq (a b n) : Sx a b n = {ts | StrictMono ts} ∩ Cb a b (Fin n) := rfl
theorem Sx_meas (a b n) : MeasurableSet (Sx a b n) := (sm_meas n).inter (Cb_meas a b _)
/-- almost every family of times is injective -/
theorem inj_ae (n : ℕ) : ∀ᵐ ts : Fin n → ℝ, Function.Injective ts := by
  have h : ∀ i j : Fin n, i ≠ j → ∀ᵐ ts : Fin n → ℝ, ts i ≠ ts j := fun i j hij => by
    let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) - LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j
    have hL : (LinearMap.ker L) ≠ ⊤ := fun h => by
      have : L (Pi.single i 1) = 0 := by rw [← LinearMap.mem_ker, h]; trivial
      simp [L, Pi.single_apply, hij.symm] at this
    have := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) (LinearMap.ker L) hL
    refine measure_mono_null (fun ts hts => ?_) this
    have : ts i = ts j := not_not.1 hts
    show L ts = 0; simp [L, this]
  have h2 : ∀ i j : Fin n, ∀ᵐ ts : Fin n → ℝ, ts i = ts j → i = j := fun i j => by
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun _ _ => hij
    · exact (h i j hij).mono fun ts h1 h2 => absurd h2 h1
  exact (ae_all_iff.2 fun i => ae_all_iff.2 fun j => h2 i j).mono fun ts h i j => h i j
theorem sort_unique {n : ℕ} {ts : Fin n → ℝ} (h : Function.Injective ts) : ∃! σ : Equiv.Perm (Fin n), StrictMono (ts ∘ σ) := by
  refine ⟨Tuple.sort ts, (Tuple.monotone_sort ts).strictMono_of_injective (h.comp (Tuple.sort ts).injective), fun τ hτ => ?_⟩
  have h1 : StrictMono (ts ∘ Tuple.sort ts) := (Tuple.monotone_sort ts).strictMono_of_injective (h.comp (Tuple.sort ts).injective)
  have : ts ∘ τ = ts ∘ Tuple.sort ts := (StrictMono.range_inj hτ h1).1 (by rw [Set.range_comp, Set.range_comp, τ.range_eq_univ, (Tuple.sort ts).range_eq_univ])
  exact Equiv.ext fun i => h (congrFun this i)
theorem perm_mp {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) : MeasurePreserving (fun ts : κ → ℝ => ts ∘ e) volume volume :=
by
  have h := volume_measurePreserving_piCongrLeft (fun _ : ι => ℝ) e.symm
  have : (fun ts : κ → ℝ => ts ∘ e) = MeasurableEquiv.piCongrLeft (fun _ : ι => ℝ) e.symm := by
    funext f i
    have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ι => ℝ) e.symm f (e i)
    simpa using this.symm
  rw [this]; exact h
theorem perm_int {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (f : (ι → ℝ) → ℝ≥0∞) (hf : Measurable f) : ∫⁻ ts : κ → ℝ, f (ts ∘ e) = ∫⁻ ts, f ts := (perm_mp e).lintegral_comp hf

variable (Ψ : Multiset (ℝ × E) → ℝ≥0∞) (hΨ : ∀ (n : ℕ) (ev : Fin n → E), Measurable fun ts : Fin n → ℝ => Ψ (ms ts ev)) (a b : ℝ)
include hΨ
theorem hΨ' {ι : Type} [Fintype ι] (ev : ι → E) : Measurable fun ts : ι → ℝ => Ψ (ms ts ev) := by
  let e := (Fintype.equivFin ι).symm
  have h := (hΨ _ (ev ∘ e)).comp (perm_mp e).measurable
  have e1 : (fun ts : ι → ℝ => Ψ (ms ts ev)) = (fun ts => Ψ (ms ts (ev ∘ e))) ∘ fun ts => ts ∘ e := by
    funext ts; exact (congrArg Ψ (ms_equiv e ts ev)).symm
  rw [e1]; exact h
/-- ordered against unordered -/
theorem ord (n : ℕ) : ∑' ev : Fin n → E, ∫⁻ ts in Cb a b (Fin n), Ψ (ms ts ev) = (n.factorial : ℝ≥0∞) * ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, Ψ (ms ts ev) := by
  classical
  let G : (Fin n → E) → (Fin n → ℝ) → ℝ≥0∞ := fun ev => (Sx a b n).indicator fun ts => Ψ (ms ts ev)
  have mG : ∀ ev, Measurable (G ev) := fun ev => (hΨ n ev).indicator (Sx_meas a b n)
  have e1 : ∀ ev, ∫⁻ ts in Cb a b (Fin n), Ψ (ms ts ev) = ∑ σ : Equiv.Perm (Fin n), ∫⁻ ts, G (ev ∘ σ) ts := fun ev => by
    rw [← lintegral_indicator (Cb_meas a b _)]
    have : ∀ σ : Equiv.Perm (Fin n), ∫⁻ ts, G (ev ∘ σ) ts = ∫⁻ ts, G (ev ∘ σ) (ts ∘ σ) := fun σ => (perm_int σ _ (mG _)).symm
    simp only [this]
    rw [← lintegral_finset_sum _ fun (σ : Equiv.Perm (Fin n)) _ => show Measurable fun ts => G (ev ∘ σ) (ts ∘ σ) from (mG _).comp (perm_mp σ).measurable]
    refine lintegral_congr_ae ((inj_ae n).mono fun ts hts => ?_)
    obtain ⟨σ, hσ, hu⟩ := sort_unique hts
    have cb : ∀ τ : Equiv.Perm (Fin n), ts ∘ τ ∈ Cb a b (Fin n) ↔ ts ∈ Cb a b (Fin n) := fun τ => ⟨fun h i => by have := h (τ.symm i); simpa using this, fun h i => h (τ i)⟩
    show _ = ∑ τ : Equiv.Perm (Fin n), G (ev ∘ τ) (ts ∘ τ)
    rw [Finset.sum_eq_single σ (fun τ _ hτ => Set.indicator_of_notMem (fun h => hτ (hu τ h.1)) _) fun h => absurd (Finset.mem_univ _) h]
    by_cases h : ts ∈ Cb a b (Fin n)
    · rw [Set.indicator_of_mem h]
      show _ = (Sx a b n).indicator _ _
      rw [Set.indicator_of_mem (show ts ∘ σ ∈ Sx a b n from ⟨hσ, (cb σ).2 h⟩), ms_equiv]
    · rw [Set.indicator_of_notMem h]
      exact (Set.indicator_of_notMem (fun h' => h ((cb σ).1 h'.2)) _).symm
  simp only [e1]
  rw [Summable.tsum_finsetSum fun σ _ => ENNReal.summable]
  have e2 : ∀ σ : Equiv.Perm (Fin n), ∑' ev : Fin n → E, ∫⁻ ts, G (ev ∘ σ) ts = ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, Ψ (ms ts ev) := fun σ => by
    rw [← (Equiv.arrowCongr σ (Equiv.refl E)).tsum_eq]
    refine tsum_congr fun ev => ?_
    rw [← lintegral_indicator (Sx_meas a b n)]
    have : (Equiv.arrowCongr σ (Equiv.refl E)) ev ∘ σ = ev := by funext i; simp [Equiv.arrowCongr]
    rw [this]
  simp only [e2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
variable (p : E → Prop)
/-- unordered integral over two classes -/
def TT (k l : ℕ) : ℝ≥0∞ := ∑' e1 : Fin k → {e // p e}, ∑' e2 : Fin l → {e // ¬ p e}, ∫⁻ s in Cb a b (Fin k), ∫⁻ t in Cb a b (Fin l), Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1)
theorem sub_term (n : ℕ) (S : Finset (Fin n)) [DecidablePred p] :
    ∑' ev : Fin n → E, (if (Finset.univ.filter fun i => p (ev i)) = S then ∫⁻ ts in Cb a b (Fin n), Ψ (ms ts ev) else 0) = TT Ψ a b p S.card (n - S.card) := by
  classical
  have hc : Sᶜ.card = n - S.card := by rw [Finset.card_compl, Fintype.card_fin]
  let e : Fin S.card ⊕ Fin (n - S.card) ≃ Fin n := finSumEquivOfFinset rfl hc
  have eL : ∀ i, e (Sum.inl i) ∈ S := fun i => by simp only [e, finSumEquivOfFinset_inl]; exact S.orderEmbOfFin_mem rfl i
  have eR : ∀ i, e (Sum.inr i) ∉ S := fun i => by simp only [e, finSumEquivOfFinset_inr]; exact Finset.mem_compl.1 (Sᶜ.orderEmbOfFin_mem hc i)
  let g : (Fin S.card → {e // p e}) × (Fin (n - S.card) → {e // ¬ p e}) → Fin n → E := fun z => (Sum.elim (fun i => (z.1 i).1) fun i => (z.2 i).1) ∘ e.symm
  have gl : ∀ z i, g z (e (Sum.inl i)) = (z.1 i).1 := fun z i => by simp [g]
  have gr : ∀ z i, g z (e (Sum.inr i)) = (z.2 i).1 := fun z i => by simp [g]
  have gi : Function.Injective g := fun z z' h => by
    refine Prod.ext (funext fun i => Subtype.ext ?_) (funext fun i => Subtype.ext ?_)
    · rw [← gl, ← gl, h]
    · rw [← gr, ← gr, h]
  have cls : ∀ z, (Finset.univ.filter fun i => p (g z i)) = S := fun z => by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · rw [gl]; exact ⟨fun _ => eL j, fun _ => (z.1 j).2⟩
    · rw [gr]; exact ⟨fun h => absurd h (z.2 j).2, fun h => absurd h (eR j)⟩
  rw [← gi.tsum_eq (f := fun ev => if (Finset.univ.filter fun i => p (ev i)) = S then ∫⁻ ts in Cb a b (Fin n), Ψ (ms ts ev) else 0) fun ev hev => ?_]
  · unfold TT
    rw [ENNReal.tsum_prod']
    refine tsum_congr fun e1 => tsum_congr fun e2 => ?_
    rw [if_pos (cls (e1, e2)), ← lintegral_indicator (Cb_meas a b _)]
    have mI : Measurable ((Cb a b (Fin n)).indicator fun ts => Ψ (ms ts (g (e1, e2)))) := (hΨ n _).indicator (Cb_meas a b _)
    rw [← perm_int e.symm _ (mI)]
    have mp := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin S.card ⊕ Fin (n - S.card) => ℝ)
    have mJ : Measurable fun z : (Fin S.card → ℝ) × (Fin (n - S.card) → ℝ) => (Cb a b (Fin S.card)).indicator (fun s => (Cb a b (Fin (n - S.card))).indicator (fun t => Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1)) z.2) z.1 := by
      have : (fun z : (Fin S.card → ℝ) × (Fin (n - S.card) → ℝ) => (Cb a b (Fin S.card)).indicator (fun s => (Cb a b (Fin (n - S.card))).indicator (fun t => Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1)) z.2) z.1) =
          (Cb a b (Fin S.card) ×ˢ Cb a b (Fin (n - S.card))).indicator fun z => Ψ (ms (Sum.elim z.1 z.2) (Sum.elim (fun i => (e1 i).1) fun i => (e2 i).1)) := by
        funext z
        by_cases h1 : z.1 ∈ Cb a b (Fin S.card) <;> by_cases h2 : z.2 ∈ Cb a b (Fin (n - S.card)) <;> simp [h1, h2, ms_sum]
      rw [this]
      exact ((hΨ' Ψ hΨ _).comp ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin S.card ⊕ Fin (n - S.card) => ℝ).symm.measurable)).indicator ((Cb_meas a b _).prod (Cb_meas a b _))
    have key : ∀ ts : Fin S.card ⊕ Fin (n - S.card) → ℝ, (Cb a b (Fin n)).indicator (fun ts => Ψ (ms ts (g (e1, e2)))) (ts ∘ e.symm) =
        (Cb a b (Fin S.card)).indicator (fun s => (Cb a b (Fin (n - S.card))).indicator (fun t => Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1)) (ts ∘ Sum.inr)) (ts ∘ Sum.inl) := fun ts => by
      have c : ts ∘ e.symm ∈ Cb a b (Fin n) ↔ ts ∘ Sum.inl ∈ Cb a b (Fin S.card) ∧ ts ∘ Sum.inr ∈ Cb a b (Fin (n - S.card)) := by
        constructor
        · intro h; exact ⟨fun i => by have := h (e (Sum.inl i)); simpa using this, fun i => by have := h (e (Sum.inr i)); simpa using this⟩
        · rintro ⟨h1, h2⟩ i
          obtain ⟨j | j, rfl⟩ := e.surjective i
          · simpa using h1 j
          · simpa using h2 j
      by_cases h : ts ∘ e.symm ∈ Cb a b (Fin n)
      · obtain ⟨h1, h2⟩ := c.1 h
        rw [Set.indicator_of_mem h, Set.indicator_of_mem h1, Set.indicator_of_mem h2, show g (e1, e2) = (Sum.elim (fun i => (e1 i).1) fun i => (e2 i).1) ∘ e.symm from rfl, ms_equiv, ms_sum]; rfl
      · rw [Set.indicator_of_notMem h]
        by_cases h1 : ts ∘ Sum.inl ∈ Cb a b (Fin S.card)
        · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem fun h2 => h (c.2 ⟨h1, h2⟩)]
        · rw [Set.indicator_of_notMem h1]
    simp only [key]
    rw [← lintegral_indicator (Cb_meas a b _)]
    refine (mp.lintegral_comp mJ).trans ?_
    rw [Measure.volume_eq_prod, lintegral_prod _ mJ.aemeasurable]
    refine lintegral_congr fun s => ?_
    by_cases h : s ∈ Cb a b (Fin S.card)
    · simp only [Set.indicator_of_mem h]; rw [lintegral_indicator (Cb_meas a b _)]
    · simp only [Set.indicator_of_notMem h, lintegral_zero]
  · have h : (Finset.univ.filter fun i => p (ev i)) = S := by by_contra h; exact hev (by simp only [if_neg h])
    refine ⟨(fun i => ⟨ev (e (Sum.inl i)), ?_⟩, fun i => ⟨ev (e (Sum.inr i)), ?_⟩), ?_⟩
    · exact (Finset.mem_filter.1 ((Finset.ext_iff.1 h _).2 (eL i))).2
    · exact fun hp => eR i ((Finset.ext_iff.1 h _).1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hp⟩))
    · funext i; obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp [g]
/-- **the shuffle identity**, for a function of the multiset of labelled times -/
theorem shuffle [Countable E] : ∑' n : ℕ, ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, Ψ (ms ts ev) =
    ∑' k : ℕ, ∑' e1 : Fin k → {e // p e}, ∫⁻ s in Sx a b k, ∑' l : ℕ, ∑' e2 : Fin l → {e // ¬ p e}, ∫⁻ t in Sx a b l, Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1) := by
  classical
  have fz : ∀ n : ℕ, (n.factorial : ℝ≥0∞) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have ft : ∀ n : ℕ, (n.factorial : ℝ≥0∞) ≠ ⊤ := fun n => ENNReal.natCast_ne_top _
  -- joint measurability
  have mJ : ∀ (k l : ℕ) (e1 : Fin k → {e // p e}) (e2 : Fin l → {e // ¬ p e}), Measurable fun z : (Fin k → ℝ) × (Fin l → ℝ) => Ψ (ms z.1 (fun i => (e1 i).1) + ms z.2 fun i => (e2 i).1) := fun k l e1 e2 => by
    have := (hΨ' Ψ hΨ (Sum.elim (fun i => (e1 i).1) fun i => (e2 i).1)).comp ((MeasurableEquiv.sumPiEquivProdPi fun _ : Fin k ⊕ Fin l => ℝ).symm.measurable)
    have e : (fun z : (Fin k → ℝ) × (Fin l → ℝ) => Ψ (ms z.1 (fun i => (e1 i).1) + ms z.2 fun i => (e2 i).1)) = fun z => Ψ (ms (Sum.elim z.1 z.2) (Sum.elim (fun i => (e1 i).1) fun i => (e2 i).1)) := by
      funext z; rw [ms_sum]; rfl
    rw [e]; exact this
  -- left side
  have L : ∀ n, ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, Ψ (ms ts ev) = ∑ kl ∈ Finset.antidiagonal n, TT Ψ a b p kl.1 kl.2 / (kl.1.factorial * kl.2.factorial) := fun n => by
    have h1 := ord Ψ hΨ a b n
    have h2 : ∑' ev : Fin n → E, ∫⁻ ts in Cb a b (Fin n), Ψ (ms ts ev) = ∑ S : Finset (Fin n), TT Ψ a b p S.card (n - S.card) := by
      simp only [← sub_term Ψ hΨ a b p n]
      rw [← Summable.tsum_finsetSum fun σ _ => ENNReal.summable]
      refine tsum_congr fun ev => ?_
      rw [Finset.sum_ite_eq]; simp
    have h3 : ∑ S : Finset (Fin n), TT Ψ a b p S.card (n - S.card) = ∑ kl ∈ Finset.antidiagonal n, (n.choose kl.1 : ℝ≥0∞) * TT Ψ a b p kl.1 kl.2 := by
      have := Finset.sum_powerset_apply_card (fun k => TT Ψ a b p k (n - k)) (x := (Finset.univ : Finset (Fin n)))
      rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at this
      rw [this, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun k l => (n.choose k : ℝ≥0∞) * TT Ψ a b p k l)]
      exact Finset.sum_congr rfl fun k _ => by rw [nsmul_eq_mul]
    rw [h2, h3] at h1
    have h4 : ∑' ev : Fin n → E, ∫⁻ ts in Sx a b n, Ψ (ms ts ev) = (∑ kl ∈ Finset.antidiagonal n, (n.choose kl.1 : ℝ≥0∞) * TT Ψ a b p kl.1 kl.2) / n.factorial := by
      rw [h1, mul_comm, ENNReal.mul_div_cancel_right (fz n) (ft n)]
    rw [h4, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hn := Finset.mem_antidiagonal.1 hkl
    have hf : (n.factorial : ℝ≥0∞) = (n.choose kl.1 : ℝ≥0∞) * (kl.1.factorial * kl.2.factorial) := by
      have := Nat.choose_mul_factorial_mul_factorial (show kl.1 ≤ n by omega)
      rw [show n - kl.1 = kl.2 by omega] at this
      rw [← this]; push_cast; ring
    have cz : (n.choose kl.1 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.choose_pos (show kl.1 ≤ n by omega)).ne'
    have ct : (n.choose kl.1 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
    rw [hf, ENNReal.mul_inv (Or.inl cz) (Or.inl ct), div_eq_mul_inv]
    calc _ = ((n.choose kl.1 : ℝ≥0∞) * (n.choose kl.1 : ℝ≥0∞)⁻¹) * (TT Ψ a b p kl.1 kl.2 * (kl.1.factorial * kl.2.factorial : ℝ≥0∞)⁻¹) := by ring
      _ = _ := by rw [ENNReal.mul_inv_cancel cz ct, one_mul]
  -- right side
  have R : ∀ k l, TT Ψ a b p k l / (k.factorial * l.factorial) = ∑' e1 : Fin k → {e // p e}, ∫⁻ s in Sx a b k, ∑' e2 : Fin l → {e // ¬ p e}, ∫⁻ t in Sx a b l, Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1) := fun k l => by
    let v1 : ℝ × {e // p e} → ℝ × E := fun z => (z.1, z.2.1)
    let v2 : ℝ × {e // ¬ p e} → ℝ × E := fun z => (z.1, z.2.1)
    have m1 : ∀ {n} (s : Fin n → ℝ) (e1 : Fin n → {e // p e}), (ms s e1).map v1 = ms s fun i => (e1 i).1 := fun s e1 => by unfold ms; rw [Multiset.map_map]; rfl
    have m2 : ∀ {n} (s : Fin n → ℝ) (e2 : Fin n → {e // ¬ p e}), (ms s e2).map v2 = ms s fun i => (e2 i).1 := fun s e2 => by unfold ms; rw [Multiset.map_map]; rfl
    -- inner
    have inner : ∀ (e1 : Fin k → {e // p e}) (s : Fin k → ℝ), ∑' e2 : Fin l → {e // ¬ p e}, ∫⁻ t in Cb a b (Fin l), Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1) =
        l.factorial * ∑' e2 : Fin l → {e // ¬ p e}, ∫⁻ t in Sx a b l, Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1) := fun e1 s => by
      have := ord (fun M : Multiset (ℝ × {e // ¬ p e}) => Ψ (ms s (fun i => (e1 i).1) + M.map v2)) (fun n e2 => by
        simp only [m2]; exact (mJ k n e1 e2).comp measurable_prodMk_left) a b l
      simpa only [m2] using this
    let Θ : Multiset (ℝ × {e // p e}) → ℝ≥0∞ := fun M => ∑' e2 : Fin l → {e // ¬ p e}, ∫⁻ t in Sx a b l, Ψ (M.map v1 + ms t fun i => (e2 i).1)
    have hΘ : ∀ (n : ℕ) (e1 : Fin n → {e // p e}), Measurable fun s : Fin n → ℝ => Θ (ms s e1) := fun n e1 => by
      simp only [Θ, m1]
      exact Measurable.ennreal_tsum fun e2 => (mJ n l e1 e2).lintegral_prod_right'
    have o2 := ord Θ hΘ a b k
    simp only [Θ, m1] at o2
    have h1 : TT Ψ a b p k l = l.factorial * (k.factorial * ∑' e1 : Fin k → {e // p e}, ∫⁻ s in Sx a b k, ∑' e2 : Fin l → {e // ¬ p e}, ∫⁻ t in Sx a b l, Ψ (ms s (fun i => (e1 i).1) + ms t fun i => (e2 i).1)) := by
      rw [← o2, ← ENNReal.tsum_mul_left]
      unfold TT
      refine tsum_congr fun e1 => ?_
      rw [← lintegral_tsum fun e2 => ((mJ k l e1 e2).lintegral_prod_right').aemeasurable, ← lintegral_const_mul' _ _ (ft l)]
      exact lintegral_congr fun s => inner e1 s
    rw [h1, ← mul_assoc, mul_comm (l.factorial : ℝ≥0∞), mul_comm, ENNReal.mul_div_cancel_right (mul_ne_zero (fz k) (fz l)) (ENNReal.mul_ne_top (ft k) (ft l))]
  simp only [L]
  have S : ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, TT Ψ a b p kl.1 kl.2 / (kl.1.factorial * kl.2.factorial) = ∑' kl : ℕ × ℕ, TT Ψ a b p kl.1 kl.2 / (kl.1.factorial * kl.2.factorial) := by
    rw [← Finset.sigmaAntidiagonalEquivProd.tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun n => ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort]; rfl
  rw [S, ENNReal.tsum_prod']
  refine tsum_congr fun k => ?_
  simp only [R]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun e1 => ?_
  rw [lintegral_tsum fun l => (Measurable.ennreal_tsum fun e2 => (mJ k l e1 e2).lintegral_prod_right').aemeasurable]
end FH.HX.Sh
#print axioms FH.HX.Sh.shuffle
#print axioms FH.HX.Sh.sub_term

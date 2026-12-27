/-
FH.PF_Zs: the sums of (C5) as sums over finite lists of an arbitrary countable set of labels, with an arbitrary support function for the compatibility (`Zs`): absolute convergence, zero labels, choices (`fib3`), replacement one coordinate at a time (`hyb`). No axioms, no `sorry`.
-/
import FH.PF_Cmb
import FH.PF_Map
open MeasureTheory
open scoped ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PF
open FH.C FH.R5 FH.R6 Classical
variable {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {E : M.Hist → ML M → ℂ} {K : ℝ≥0} {y : Fld}
def zt {P I : Type} [Fintype I] (ℓ : P → Label M g) (T : P → Finset M.Cell) (E : M.Hist → ML M → ℂ) (y : Fld) (p : I → P) : ℂ :=
  if Pairwise (fun i j => Disjoint (T (p i)) (T (p j))) then Te (fun i => ℓ (p i)) E y else 0
def Zs {P : Type} (ℓ : P → Label M g) (T : P → Finset M.Cell) (E : M.Hist → ML M → ℂ) (y : Fld) : ℂ := ∑' x : Ls P, ((wf x.1 : ℝ) : ℂ) * zt ℓ T E y x.2
/-- the labels of a family are labels, with summable coefficients -/
structure LS {P : Type} (mG : MeasurableSpace (ML M)) (agree : Finset M.Cell → M.Hist → M.Hist → Prop) (y : Fld) (ℓ : P → Label M g) : Prop where
  lo : ∀ p, LO mG agree y (ℓ p)
  sA : ∑' p, ENNReal.ofReal (ℓ p).A ≠ ⊤
lemma nw (n : ℕ) (z : ℂ) : ‖((wf n : ℝ) : ℂ) * z‖ₑ = (wf n : ℝ≥0∞) * ‖z‖ₑ := by
  rw [enorm_mul]; congr 1
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (NNReal.coe_nonneg (wf n)), ENNReal.ofReal_coe_nnreal]
/-- absolute summability from a finite sum of norms -/
lemma sm {X : Type*} {f : X → ℂ} (h : ∑' x, ‖f x‖ₑ ≠ ⊤) : Summable f := Summable.of_nnnorm (ENNReal.tsum_coe_ne_top_iff_summable.1 h)
section
variable {P : Type} {ℓ : P → Label M g} {T : P → Finset M.Cell} (ev : Ev M mG g) (hE : EO mG g E K)
include ev hE in
theorem Te_en {I : Type} [Fintype I] {L : I → Label M g} (hL : ∀ i, LO mG agree y (L i)) : ‖Te L E y‖ₑ ≤ K * ∏ i, ENNReal.ofReal (L i).A := by
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal (Te_le ev hE hL)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (NNReal.coe_nonneg K), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_prod_of_nonneg fun i _ => (hL i).A0]
variable (hL : LS mG agree y ℓ)
include ev hE hL
theorem zt_en {I : Type} [Fintype I] (p : I → P) : ‖zt ℓ T E y p‖ₑ ≤ K * ∏ i, ENNReal.ofReal (ℓ (p i)).A := by
  unfold zt; split_ifs
  · exact Te_en ev hE fun i => hL.lo _
  · simp
theorem Zs_fin : ∑' x : Ls P, (wf x.1 : ℝ≥0∞) * ‖zt ℓ T E y x.2‖ₑ ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := K)) (ls_fin hL.sA)) ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [mul_left_comm]; exact mul_le_mul_left' (zt_en ev hE hL x.2) _
theorem Zs_sum : Summable fun x : Ls P => ((wf x.1 : ℝ) : ℂ) * zt ℓ T E y x.2 := sm (by simp only [nw]; exact Zs_fin ev hE hL)
end
/-- the representation (C5) is such a sum -/
theorem Zrep_eq (ev : Ev M mG g) {U : Pot M} {F : Fam M g} (hE : EO mG g (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) K) (hL : LS mG agree y F.lab) : Zrep U F y = Zs F.lab (fun a => (F.lab a).S) (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) y := by
  unfold Zs
  rw [(Zs_sum ev hE hL).tsum_sigma]
  unfold Zrep
  refine tsum_congr fun n => ?_
  dsimp only
  rw [tsum_mul_left]
  congr 1
  unfold wf; push_cast; rfl
/-! ## zero labels -/
theorem Te_zero {I : Type} [Fintype I] {L : I → Label M g} (i : I) (h : ∀ ω G θ s y, (L i).f ω G θ s y = 0) : Te L E y = 0 := by
  unfold Te inn
  have : ∀ θ : ∀ i, (L i).Θ, ∫ ω, E ω (unM L θ) * ∏ i, (L i).f ω (unM L θ) (θ i).1 (θ i).2 y ∂M.mu g (unM L θ) = 0 := fun θ => by
    refine (integral_congr_ae (ae_of_all _ fun ω => ?_)).trans (integral_zero _ _)
    dsimp only; rw [Finset.prod_eq_zero (Finset.mem_univ i) (h _ _ _ _ _), mul_zero]
  simp only [this, integral_zero]
/-- the zero label -/
def zl (M : PM) (g : ℝ) : Label M g where
  S := ∅
  m := 1
  Θ₀ := Unit
  π₀ := Measure.dirac ()
  marks _ := ∅
  nF := Empty
  x := Empty.elim
  r := Empty.elim
  f _ _ _ _ _ := 0
  A := 0
theorem zl_lo : LO mG agree y (zl M g) := by
  haveI : ∀ i : (zl M g).nF, IsProbabilityMeasure (M.trLaw ((zl M g).x i) ((zl M g).r i) (M.nT g ((zl M g).r i))) := fun i => Empty.elim i
  haveI : IsProbabilityMeasure (zl M g).π₀ := Measure.dirac.isProbabilityMeasure
  exact ⟨by unfold Label.π; infer_instance, measurable_const, fun θ z hz => absurd hz (Finset.notMem_empty z), le_rfl, fun _ => 0, measurable_const, ae_of_all _ fun θ => ⟨fun _ _ => rfl, fun _ _ => by show ‖(0:ℂ)‖ ≤ 0; simp, fun _ _ _ => rfl⟩⟩
/-- the index set may be enlarged by zero labels -/
theorem Zs_ext {Q P : Type} {ℓ : Q → Label M g} {T : Q → Finset M.Cell} {ℓ' : P → Label M g} {T' : P → Finset M.Cell} (e : Q → P) (he : Function.Injective e) (h1 : ∀ a, ℓ' (e a) = ℓ a) (h2 : ∀ a, T' (e a) = T a)
    (h3 : ∀ p, p ∉ Set.range e → ℓ' p = zl M g) : Zs ℓ T E y = Zs ℓ' T' E y := by
  let J : Ls Q → Ls P := fun x => ⟨x.1, e ∘ x.2⟩
  have hJ : Function.Injective J := by
    rintro ⟨n, x⟩ ⟨m, x'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    subst h1
    have := eq_of_heq h2
    congr 1; exact funext fun i => he (congrFun this i)
  unfold Zs
  rw [← hJ.tsum_eq (f := fun x : Ls P => ((wf x.1 : ℝ) : ℂ) * zt ℓ' T' E y x.2)]
  · refine tsum_congr fun x => ?_
    simp only [J, zt, Function.comp, h1, h2]
  · intro x hx
    by_contra h
    apply hx
    have : ∃ i, x.2 i ∉ Set.range e := by
      by_contra h'; push_neg at h'
      choose q hq using h'
      exact h ⟨⟨x.1, q⟩, by obtain ⟨n, x⟩ := x; simp only [J]; congr 1; exact funext hq⟩
    obtain ⟨i, hi⟩ := this
    dsimp only
    unfold zt
    rw [Te_zero (L := fun i => ℓ' (x.2 i)) i (fun ω G => by dsimp only; rw [h3 _ hi]; intro _ _ _; rfl), ite_self, mul_zero]
/-! ## choices -/
section fib
variable {B C : Type} [Fintype C]
def eC : (Σ x : Ls B, Fin x.1 → C) ≃ Ls (B × C) where
  toFun x := ⟨x.1.1, fun i => (x.1.2 i, x.2 i)⟩
  invFun x := ⟨⟨x.1, fun i => (x.2 i).1⟩, fun i => (x.2 i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl
theorem fib2 {f : Ls (B × C) → ℂ} (s : Summable f) : ∑' x, f x = ∑' x : Ls B, ∑ k : Fin x.1 → C, f ⟨x.1, fun i => (x.2 i, k i)⟩ := by
  have s' : Summable fun c : (Σ x : Ls B, Fin x.1 → C) => f (eC c) := eC.summable_iff.2 s
  rw [← eC.tsum_eq f, s'.tsum_sigma]
  exact tsum_congr fun x => tsum_fintype _
theorem fib3 {ℓ : B × C → Label M g} {T : B → Finset M.Cell} (ev : Ev M mG g) (hE : EO mG g E K) (hL : LS mG agree y ℓ) : Zs ℓ (fun p => T p.1) E y =
    ∑' x : Ls B, ((wf x.1 : ℝ) : ℂ) * (if Pairwise (fun i j => Disjoint (T (x.2 i)) (T (x.2 j))) then ∑ k : Fin x.1 → C, Te (fun i => ℓ (x.2 i, k i)) E y else 0) := by
  have s : Summable fun x : Ls (B × C) => ((wf x.1 : ℝ) : ℂ) * zt ℓ (fun p => T p.1) E y x.2 := Zs_sum ev hE hL
  refine (fib2 s).trans (tsum_congr fun x => ?_)
  refine (Finset.mul_sum (Finset.univ : Finset (Fin x.1 → C)) (fun k => zt ℓ (fun p => T p.1) E y fun i => (x.2 i, k i)) ((wf x.1 : ℝ) : ℂ)).symm.trans ?_
  congr 1
  unfold zt
  by_cases h : Pairwise (fun i j => Disjoint (T (x.2 i)) (T (x.2 j)))
  · rw [if_pos h]; exact Finset.sum_congr rfl fun k _ => if_pos h
  · rw [if_neg h]; exact Finset.sum_eq_zero fun k _ => if_neg h
end fib
/-! ## one coordinate at a time -/
theorem hyb {X C : Type*} [Fintype C] {n : ℕ} (Φ : (Fin n → X) → ℂ) (L1 L2 : Fin n → C → X)
    (h : ∀ i (o : Fin n → X), (∀ j, ∃ k, o j = L1 j k ∨ o j = L2 j k) → ∑ k, Φ (Function.update o i (L1 i k)) = ∑ k, Φ (Function.update o i (L2 i k))) :
    ∑ k : Fin n → C, Φ (fun i => L1 i (k i)) = ∑ k : Fin n → C, Φ (fun i => L2 i (k i)) := by
  have key : ∀ s : Finset (Fin n), ∑ k : Fin n → C, Φ (fun i => if i ∈ s then L2 i (k i) else L1 i (k i)) = ∑ k : Fin n → C, Φ (fun i => L1 i (k i)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [← ih]
      have sp : ∀ Ψ : (Fin n → C) → ℂ, ∑ k, Ψ k = ∑ q : {j // j ≠ a} → C, ∑ t : C, Ψ ((Equiv.piSplitAt a fun _ => C).symm (t, q)) := fun Ψ => by
        rw [← (Equiv.piSplitAt a fun _ => C).symm.sum_comp Ψ, Fintype.sum_prod_type, Finset.sum_comm]
      rw [sp, sp]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hC : Nonempty C
      · obtain ⟨t0⟩ := hC
        set k0 := (Equiv.piSplitAt a fun _ => C).symm (t0, q)
        have h0 := h a (fun i => if i ∈ s then L2 i (k0 i) else L1 i (k0 i)) fun j => ⟨k0 j, by by_cases hj : j ∈ s <;> simp [hj]⟩
        have at1 : ∀ t, (Equiv.piSplitAt a fun _ => C).symm (t, q) a = t := fun t => by simp [Equiv.piSplitAt]
        have at2 : ∀ t j, j ≠ a → (Equiv.piSplitAt a fun _ => C).symm (t, q) j = k0 j := fun t j hj => by simp [k0, Equiv.piSplitAt, hj]
        refine Eq.trans ?_ (h0.symm.trans ?_)
        · refine Finset.sum_congr rfl fun t _ => congrArg Φ (funext fun j => ?_)
          by_cases hj : j = a
          · subst hj; rw [Function.update_self, if_pos (Finset.mem_insert_self _ _), at1]
          · rw [Function.update_of_ne hj, at2 t j hj]; simp [Finset.mem_insert, hj]
        · refine Finset.sum_congr rfl fun t _ => congrArg Φ (funext fun j => ?_)
          by_cases hj : j = a
          · subst hj; rw [Function.update_self, if_neg ha, at1]
          · rw [Function.update_of_ne hj, at2 t j hj]
      · haveI := not_nonempty_iff.1 hC; simp
  have := key Finset.univ
  simp only [Finset.mem_univ, if_true] at this
  exact this.symm
end FH.PF
#print axioms FH.PF.Zrep_eq
#print axioms FH.PF.Zs_ext
#print axioms FH.PF.fib3
#print axioms FH.PF.hyb

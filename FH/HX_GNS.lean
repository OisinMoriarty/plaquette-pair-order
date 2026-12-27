/-
FH.HX_GNS: the limit state of Lemma I.15 as a Hilbert space.  `BF n` = bounded sequences of matrices, form `lim_𝓤 σ_k(X_k†Y_k)`, completed: `HS σ 𝓤`.
Deviation: an ultrafilter limit of the finite systems is used in place of a diagonal subsequence and the algebra of two infinite copies.
The inner product of a completion is re-derived as in Mathlib's file on this subject, which is not built locally.
-/
import FH.HX_I14
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.Ultrafilter

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

/-! ## completion of a semi-inner-product space -/
section Cpl
open UniformSpace Function
variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℂ E]
instance cInner : Inner ℂ (Completion E) where
  inner := curry <| (Completion.isDenseInducing_coe.prodMap Completion.isDenseInducing_coe).extend (uncurry (inner ℂ))
lemma cinner_coe (a b : E) : inner ℂ (a : Completion E) (b : Completion E) = (inner ℂ a b : ℂ) :=
  (Completion.isDenseInducing_coe.prodMap Completion.isDenseInducing_coe).extend_eq (continuous_inner : Continuous (uncurry (inner ℂ))) (a, b)
lemma cinner_cont : Continuous (uncurry (inner ℂ (E := Completion E))) := by
  let inner' : E →+ E →+ ℂ :=
    { toFun := fun x => (innerₛₗ ℂ x).toAddMonoidHom
      map_zero' := by ext x; exact inner_zero_left _
      map_add' := fun x y => by ext z; exact inner_add_left _ _ _ }
  have : Continuous fun p : E × E => inner' p.1 p.2 := continuous_inner
  rw [inner, cInner, uncurry_curry _]
  change Continuous (((UniformSpace.Completion.isDenseInducing_toCompl E).prodMap (UniformSpace.Completion.isDenseInducing_toCompl E)).extend fun p : E × E => inner' p.1 p.2)
  exact (UniformSpace.Completion.isDenseInducing_toCompl E).extend_Z_bilin (UniformSpace.Completion.isDenseInducing_toCompl E) this
lemma cinner_c {α : Type*} [TopologicalSpace α] {f g : α → Completion E} (hf : Continuous f) (hg : Continuous g) : Continuous (fun x : α => (inner ℂ (f x) (g x) : ℂ)) :=
  cinner_cont.comp (hf.prodMk hg :)
instance cIPS : InnerProductSpace ℂ (Completion E) where
  norm_sq_eq_re_inner x := Completion.induction_on x (isClosed_eq (by fun_prop) (RCLike.continuous_re.comp (cinner_c continuous_id continuous_id)))
    fun a => by rw [Completion.norm_coe, cinner_coe, inner_self_eq_norm_sq]
  conj_inner_symm x y := Completion.induction_on₂ x y (isClosed_eq (RCLike.continuous_conj.comp (cinner_c continuous_snd continuous_fst)) (cinner_c continuous_fst continuous_snd))
    fun a b => by simp only [cinner_coe, inner_conj_symm]
  add_left x y z := Completion.induction_on₃ x y z (isClosed_eq (cinner_c (by fun_prop) (by fun_prop)) ((cinner_c (by fun_prop) (by fun_prop)).add (cinner_c (by fun_prop) (by fun_prop))))
    fun a b c => by simp only [← Completion.coe_add, cinner_coe, inner_add_left]
  smul_left x y c := Completion.induction_on₂ x y (isClosed_eq (cinner_c (continuous_fst.const_smul c) continuous_snd) ((continuous_mul_left _).comp (cinner_c continuous_fst continuous_snd)))
    fun a b => by simp only [← Completion.coe_smul c a, cinner_coe, inner_smul_left]
end Cpl

/-! ## ultrafilter limits -/
def lm (U : Ultrafilter ℕ) (f : ℕ → ℂ) : ℂ := limUnder (U : Filter ℕ) f
lemma lm_t (U : Ultrafilter ℕ) {f : ℕ → ℂ} {M : ℝ} (h : ∀ k, ‖f k‖ ≤ M) : Tendsto f U (𝓝 (lm U f)) := by
  have hc := isCompact_closedBall (0:ℂ) M
  obtain ⟨x, _, hx⟩ := hc.ultrafilter_le_nhds (U.map f) (by
    rw [le_principal_iff]; show f ⁻¹' _ ∈ (U : Filter ℕ)
    exact univ_mem' fun k => by simpa using h k)
  exact tendsto_nhds_limUnder ⟨x, hx⟩
lemma lm_eq (U : Ultrafilter ℕ) {f : ℕ → ℂ} {z : ℂ} (h : Tendsto f U (𝓝 z)) : lm U f = z := h.limUnder_eq

variable {n : ℕ → Type} [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)]
/-- bounded sequences -/
def BF (n : ℕ → Type) [∀ k, Fintype (n k)] [∀ k, DecidableEq (n k)] : Submodule ℂ (∀ k, Matrix (n k) (n k) ℂ) where
  carrier := {X | ∃ M : ℝ, ∀ k, opN (X k) ≤ M}
  zero_mem' := ⟨0, fun k => by show opN (0 : Matrix (n k) (n k) ℂ) ≤ 0; rw [opN_zero']⟩
  add_mem' := by rintro X Y ⟨M, h⟩ ⟨M', h'⟩; exact ⟨M + M', fun k => (opN_add _ _).trans (add_le_add (h k) (h' k))⟩
  smul_mem' := by rintro c X ⟨M, h⟩; exact ⟨‖c‖ * M, fun k => (opN_smul' _ _).trans (mul_le_mul_of_nonneg_left (h k) (norm_nonneg _))⟩
/-- the same module, carrying the form of `σ`, `𝓤` -/
def PH (σ : ∀ k, Matrix (n k) (n k) ℂ) (U : Ultrafilter ℕ) : Type := BF n
variable {σ : ∀ k, Matrix (n k) (n k) ℂ} {U : Ultrafilter ℕ}
instance : AddCommGroup (PH σ U) := inferInstanceAs (AddCommGroup (BF n))
instance : Module ℂ (PH σ U) := inferInstanceAs (Module ℂ (BF n))
/-- `σ_k(X_k†Y_k)` -/
def sX (σ : ∀ k, Matrix (n k) (n k) ℂ) (X Y : ∀ k, Matrix (n k) (n k) ℂ) (k : ℕ) : ℂ := ex (σ k) ((X k)ᴴ * Y k)
lemma sX_b (hσ : ∀ k, IsState (σ k)) (X Y : BF n) : ∃ M, ∀ k, ‖sX σ X.1 Y.1 k‖ ≤ M := by
  obtain ⟨M, h⟩ := X.2; obtain ⟨M', h'⟩ := Y.2
  refine ⟨M * M', fun k => (ex_norm_le (hσ k) _).trans ((opN_mul _ _).trans (mul_le_mul ((opN_star_le _).trans (h k)) (h' k) (opN_nonneg _) ((opN_nonneg _).trans (h k))))⟩
lemma sX_t (hσ : ∀ k, IsState (σ k)) (X Y : BF n) : Tendsto (sX σ X.1 Y.1) U (𝓝 (lm U (sX σ X.1 Y.1))) := by
  obtain ⟨M, h⟩ := sX_b hσ X Y; exact lm_t U h
class St (σ : ∀ k, Matrix (n k) (n k) ℂ) : Prop where
  st : ∀ k, IsState (σ k)
variable [hs : St σ]
instance pcore : PreInnerProductSpace.Core ℂ (PH σ U) where
  inner X Y := lm U (sX σ X.1 Y.1)
  conj_inner_symm X Y := by
    refine (lm_eq U ?_).symm
    refine ((Complex.continuous_conj.tendsto _).comp (sX_t (U := U) hs.st Y X)).congr fun k => ?_
    show conj (ex _ _) = ex _ _
    rw [← ex_star' (hs.st k).herm, conjTranspose_mul, conjTranspose_conjTranspose]
  re_inner_nonneg X := ge_of_tendsto ((Complex.continuous_re.tendsto _).comp (sX_t (U := U) hs.st X X)) (Eventually.of_forall fun k => ex_sq_nn (hs.st k) _)
  add_left X Y Z := lm_eq U (((sX_t (U := U) hs.st X Z).add (sX_t (U := U) hs.st Y Z)).congr fun k => by
    show ex _ _ + ex _ _ = ex _ ((X.1 k + Y.1 k)ᴴ * Z.1 k); rw [conjTranspose_add, add_mul, ex_add'])
  smul_left X Y c := lm_eq U (((sX_t (U := U) hs.st X Y).const_mul (conj c)).congr fun k => by
    show _ * ex _ _ = ex _ ((c • X.1 k)ᴴ * Y.1 k); rw [conjTranspose_smul, smul_mul_assoc, ex_smul']; rfl)
instance : SeminormedAddCommGroup (PH σ U) := InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
instance : NormedSpace ℂ (PH σ U) := InnerProductSpace.Core.toNormedSpace
instance : InnerProductSpace ℂ (PH σ U) where
  inner := (pcore (σ := σ) (U := U)).inner
  norm_sq_eq_re_inner X := by
    show (Real.sqrt _)^2 = _; exact Real.sq_sqrt (pcore.re_inner_nonneg X)
  conj_inner_symm := pcore.conj_inner_symm
  add_left := pcore.add_left
  smul_left := pcore.smul_left
/-- the Hilbert space -/
abbrev HS (σ : ∀ k, Matrix (n k) (n k) ℂ) (U : Ultrafilter ℕ) [St σ] := UniformSpace.Completion (PH σ U)
/-- class of a bounded sequence -/
def cl (σ : ∀ k, Matrix (n k) (n k) ℂ) (U : Ultrafilter ℕ) [St σ] (X : BF n) : HS σ U := UniformSpace.Completion.coe' (show PH σ U from X)
lemma cl_inner (X Y : BF n) : (inner ℂ (cl σ U X) (cl σ U Y) : ℂ) = lm U (sX σ X.1 Y.1) := cinner_coe _ _
lemma cl_tend (X Y : BF n) : Tendsto (sX σ X.1 Y.1) U (𝓝 (inner ℂ (cl σ U X) (cl σ U Y))) := by rw [cl_inner]; exact sX_t hs.st X Y
lemma cl_add (X Y : BF n) : cl σ U (X + Y) = cl σ U X + cl σ U Y := UniformSpace.Completion.coe_add (α := PH σ U) _ _
lemma cl_sub (X Y : BF n) : cl σ U (X - Y) = cl σ U X - cl σ U Y := UniformSpace.Completion.coe_sub (α := PH σ U) _ _
lemma cl_smul (c : ℂ) (X : BF n) : cl σ U (c • X) = c • cl σ U X := UniformSpace.Completion.coe_smul (X := PH σ U) c _
lemma cl_norm (X : BF n) {M : ℝ} (h0 : 0 ≤ M) (h : ∀ k, opN (X.1 k) ≤ M) : ‖cl σ U X‖ ≤ M := by
  have e : ‖cl σ U X‖^2 = (inner ℂ (cl σ U X) (cl σ U X) : ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
  have : ‖cl σ U X‖^2 ≤ M^2 := by
    rw [e]; exact le_of_tendsto ((Complex.continuous_re.tendsto _).comp (cl_tend X X)) (Eventually.of_forall fun k => (ex_le (hs.st k) _).trans (pow_le_pow_left₀ (opN_nonneg _) (h k) 2))
  exact (sq_le_sq₀ (norm_nonneg _) h0).mp this
#print axioms cl_norm
end FH.HX

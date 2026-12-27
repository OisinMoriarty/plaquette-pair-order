/-
  Continuous samples and the integrated price of a majorant on the unit cube.
-/
import FH.SH_VDense
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.VF
open FHE


variable {q : V → ℝ} {c C A B P H τ δ ρ : ℝ} {J Y G : V → V}

theorem allowance (hρ : 0 < ρ) (hp : 0 ≤ P) : ∃ δ : ℝ, 0 < δ ∧ P * δ ≤ ρ / 4 := by
  let δ := ρ/4/(P+1)
  have hd : 0 < δ := by unfold δ; positivity
  have h : δ * (P+1) = ρ/4 := div_mul_cancel₀ _ (by positivity)
  exact ⟨δ,hd,by linarith⟩

def major (q : V → ℝ) (P B τ δ : ℝ) (J Y G : V → V) (x : V) :=
  FHE.conj q (J x) + 3*τ + P*(2*FHE.sq (J x-G x)+2*δ) + 4*B*FHE.sq (J x-Y x)

theorem major_int (h : FHE.E1 q c C) (hj : L2v Q J) (hy : Continuous Y) (hg : Continuous G)
    (P B τ δ : ℝ) : IntegrableOn (major q P B τ δ J Y G) Q ∧
    (∫ x in Q, major q P B τ δ J Y G x) =
      (∫ x in Q, FHE.conj q (J x)) + 3*τ + P*(2*en Q (fun x => J x-G x)+2*δ)
        + 4*B*en Q (fun x => J x-Y x) := by
  have h1 := (FHE.conj_int h hj).1
  have h2 : IntegrableOn (fun _ => 3*τ) Q := integrableOn_const volQ_lt.ne
  have h3 := ((hj.sub (L2v_cont hg)).isq).const_mul 2
  have h4 : IntegrableOn (fun _ => 2*δ) Q := integrableOn_const volQ_lt.ne
  have h5 := ((hj.sub (L2v_cont hy)).isq).const_mul (4*B)
  have h6 : IntegrableOn (fun x => FHE.conj q (J x)+3*τ) Q := h1.add h2
  have h7 : IntegrableOn (fun x => P*(2*FHE.sq (J x-G x)+2*δ)) Q := (h3.add h4).const_mul P
  have h8 : IntegrableOn (fun x => FHE.conj q (J x)+3*τ+P*(2*FHE.sq (J x-G x)+2*δ)) Q := h6.add h7
  refine ⟨h8.add h5,?_⟩
  unfold major en
  rw [integral_add h8 h5,
    integral_add h6 h7,integral_add h1 h2,
    setIntegral_const,integral_const_mul,integral_add h3 h4,setIntegral_const,
    integral_const_mul,integral_const_mul,volQ1,one_smul,one_smul]

theorem major_ge (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 0 < τ)
    (J Y G : V → V) (x : V) {v : V} (hv : FHE.sq (G x-v) ≤ δ) :
    budget q A B H τ (J x) v (Y x) ≤ major q (penalty A B H τ) B τ δ J Y G x := by
  have hp : 0 ≤ penalty A B H τ := (by positivity : 0 ≤ 2*B).trans (penalty_ge ha ht)
  have hvg := vadd (J x-G x) (G x-v)
  rw [sub_add_sub_cancel] at hvg
  exact add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (by linarith only [hvg,hv]) hp)) le_rfl

#print axioms allowance
#print axioms major_int
#print axioms major_ge
end FH.QG.SH.VF

/-
FH.E9_Embedding. Strong convergence in the fourth power on smaller cubes follows from convergence in the first Sobolev norm.
-/
import FH.E9_Fatou
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FHE.Interior
open FHE Classical
variable {q F : V → ℝ} {A : V → V} {x y z v w p r a b : V}
variable {c C M L t s δ ε α β ω κ R ρ K : ℝ}
variable {u f : V → ℝ} {P J Z G H : V → V} {U W : Set V}
variable {i j : Fin 3} {n : ℕ}
variable {φ ψ : ℕ → V → ℝ} {S T : ℕ → V → V} {g w₀ : V → ℝ}
variable {D B : Tensor} {Y Z' : V → Tensor} {m : ℕ → ℕ} {d : ℕ → V}

def Embeds (s : ℝ) (x : V) (C : ℝ) :=
  ∀ f, Test (Qs s x) f → mass₄ (Qs s x) f ≤ C * en (Qs s x) (grad f) ^ 2

theorem weak_cut_embedding (hs : s < R) (hc : 0 ≤ C) (h : Embeds s x C)
    (hf : Test (Qs s x) f) (hu : W12 (Qs R x) u P) :
    Four (Qs s x) (fun y => f y * u y) ∧
    mass₄ (Qs s x) (fun y => f y * u y) ≤ C * en (Qs s x) (cutgrad f u P)^2 := by
  obtain ⟨φ,t,a,b⟩ := cut_limit hs hf hu
  exact a.retain (fun n => ⟨(t n).1.continuous.measurable,test_four_int (t n)⟩)
    (fun n => h _ (t n)) ((b.energy.pow 2).const_mul C) (by positivity)

theorem weak_four_bound (hr : ρ < s) (hs : s < R) (hc : 0 ≤ C) (h : Embeds s x C)
    (hu : W12 (Qs R x) u P) :
    Four (Qs ρ x) u ∧ mass₄ (Qs ρ x) u ≤ C * en (Qs s x) (cutgrad (cutoff ρ s x) u P)^2 := by
  obtain ⟨w,b⟩ := weak_cut_embedding hs hc h (cutoff_test hr x) hu
  have a := ae_restrict_mem (μ:=volume) (meas_Qs ρ x)
  have e : (fun y => u y^4) =ᵐ[volume.restrict (Qs ρ x)]
      (fun y => (cutoff ρ s x y * u y)^4) := by
    filter_upwards [a] with y hy
    rw [cutoff_one hr hy,one_mul]
  have sub := box_sub hr.le x
  exact ⟨⟨hu.fn.1, (w.int.mono_set sub).congr e.symm⟩,
    (le_of_eq (integral_congr_ae e)).trans ((w.mono_mass sub).trans b)⟩

theorem weak_four (hs : s < R) (hu : W12 (Qs R x) u P) : Four (Qs s x) u := by
  obtain ⟨r,p,h⟩ := exists_between hs
  obtain ⟨_,c,b⟩ := sob_const r x
  exact (weak_four_bound p h c b hu).1

theorem cut_vtwo (hf : Test U g) (h : Two U φ f) (a : VTwo U S P) :
    VTwo U (fun n => cutgrad g (φ n) (S n)) (cutgrad g f P) := by
  intro i
  simp only [cutgrad,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_comm _ (grad g _ i)]
  exact ((a i).coeff hf.bounded).add (h.coeff (hf.dbounded i))

structure FourLim (U : Set V) (φ : ℕ → V → ℝ) (f : V → ℝ) : Prop where
  seq : ∀ n, Four U (φ n)
  lim : Four U f
  tv : Tendsto (fun n => mass₄ U (fun y => φ n y - f y)) atTop (𝓝 0)

theorem strong_four (hs : s < R) (h : W12 (Qs R x) f P)
    (g : ∀ n, W12 (Qs R x) (φ n) (S n)) (b : Two (Qs R x) φ f)
    (a : VTwo (Qs R x) S P) : FourLim (Qs s x) φ f := by
  refine ⟨fun n => weak_four hs (g n),weak_four hs h,?_⟩
  obtain ⟨r,p,q⟩ := exists_between hs
  obtain ⟨C,c,e⟩ := sob_const r x
  have t := cut_vtwo ((cutoff_test p x).mono (box_sub q.le x)) b a
  have k := (t.dist.pow 2).const_mul C
  rw [zero_pow (by decide : 2 ≠ 0),mul_zero] at k
  refine squeeze_zero (fun _ => nn₄ _ _) (fun n => ?_) k
  have w := (weak_four_bound p q c e ((g n).minus h)).2
  have eq : cutgrad (cutoff s r x) (fun y => φ n y - f y) (fun y => S n y - P y) =
      (fun y => cutgrad (cutoff s r x) (φ n) (S n) y - cutgrad (cutoff s r x) f P y) := by
    funext y
    unfold cutgrad
    rw [smul_sub,sub_smul]
    abel
  rw [eq] at w
  refine w.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (en_nn _ _) ?_ 2) c)
  exact en_mono ((t.seq n).sub t.lim) (box_sub q.le x)

#print axioms strong_four
end FHE.Interior

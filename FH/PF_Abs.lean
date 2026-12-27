/-
FH.PF_Abs: **absolute convergence of the exact representation (C5) at `U = 0`** for the primitive labels `F_0` on `pmC` (`abs0`): the sum over all finite families converges absolutely (hence over `n` and over the families of `n` labels), every history integral converges, every parameter integral converges, and the iterated absolute integral is finite. So neither the sums nor the integrals in `exact_allC` have the default value 0. No named premise. No axioms, no `sorry`.
-/
import FH.PF_Md
import FH.PF_Zs
import FH.PE_PmC
import FH.R6_Fj
open MeasureTheory FH.C FH.PA FH.PB FH.R6 FH.HI
open scoped ENNReal NNReal
set_option linter.all false
noncomputable section
namespace FH.PF
section gen
variable {M : PM} {mG : MeasurableSpace (ML M)} {g : ℝ} {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {K : ℝ≥0} {y : Fld}
open Classical in
/-- the term of `n` labels in (C5) -/
def tm (U : Pot M) (F : Fam M g) (y : Fld) {n : ℕ} (p : Fin n → F.ι) : ℂ :=
  if Pairwise (fun i j => Disjoint (F.lab (p i)).S (F.lab (p j)).S) then Te (fun i => F.lab (p i)) (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) y else 0
/-- **absolute convergence of (C5)** -/
structure AbsC (U : Pot M) (F : Fam M g) (y : Fld) : Prop where
  /-- the sum over all finite lists of labels -/
  all : Summable fun x : Σ n : ℕ, Fin n → F.ι => ‖(((x.1.factorial : ℝ)⁻¹ : ℝ) : ℂ) * tm U F y x.2‖
  /-- the sum over the lists of length `n` -/
  fam : ∀ n : ℕ, Summable fun p : Fin n → F.ι => ‖tm U F y p‖
  /-- the sum over `n` -/
  num : Summable fun n : ℕ => ‖(((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑' p : Fin n → F.ι, tm U F y p‖
  /-- the sum is `Zrep` -/
  val : Zrep U F y = ∑' n : ℕ, (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) * ∑' p : Fin n → F.ι, tm U F y p
  /-- the parameters have a probability law -/
  law : ∀ {n : ℕ} (p : Fin n → F.ι), IsProbabilityMeasure (piM fun i => F.lab (p i))
  /-- the history integrals -/
  hist : ∀ {n : ℕ} (p : Fin n → F.ι), ∀ᵐ θ ∂piM (fun i => F.lab (p i)), Integrable (fun ω => M.w y ω * Complex.exp (U.tot y ω (unM (fun i => F.lab (p i)) θ)) * ∏ i, (F.lab (p i)).f ω (unM (fun i => F.lab (p i)) θ) (θ i).1 (θ i).2 y) (M.mu g (unM (fun i => F.lab (p i)) θ))
  /-- the parameter integrals -/
  par : ∀ {n : ℕ} (p : Fin n → F.ι), Integrable (inn (fun i => F.lab (p i)) (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) y) (piM fun i => F.lab (p i))
  /-- the iterated absolute integral -/
  dbl : ∀ {n : ℕ} (p : Fin n → F.ι), ∫⁻ θ, ∫⁻ ω, ‖M.w y ω * Complex.exp (U.tot y ω (unM (fun i => F.lab (p i)) θ)) * ∏ i, (F.lab (p i)).f ω (unM (fun i => F.lab (p i)) θ) (θ i).1 (θ i).2 y‖ₑ ∂M.mu g (unM (fun i => F.lab (p i)) θ) ∂piM (fun i => F.lab (p i)) < ⊤
theorem absC (ev : Ev M mG g) {U : Pot M} {F : Fam M g} (hE : EO mG g (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) K) (hL : LS mG agree y F.lab) : AbsC U F y := by
  classical
  have s := Zs_sum (T := fun a => (F.lab a).S) ev hE hL
  have e : ∀ x : Ls F.ι, ((wf x.1 : ℝ) : ℂ) * zt F.lab (fun a => (F.lab a).S) (fun ω G => M.w y ω * Complex.exp (U.tot y ω G)) y x.2 = (((x.1.factorial : ℝ)⁻¹ : ℝ) : ℂ) * tm U F y x.2 := fun x => by
    unfold wf tm zt; push_cast; congr!
  simp only [e] at s
  have f0 : ∀ n : ℕ, (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ) ≠ 0 := fun n => by exact_mod_cast inv_ne_zero (by exact_mod_cast n.factorial_ne_zero)
  refine ⟨s.norm, fun n => ?_, ?_, ?_, fun p => pr_L fun i => hL.lo _, fun p => (in_ae ev hE fun i => hL.lo (p i)).mono fun θ h => h.1, fun p => in_int ev hE fun i => hL.lo (p i), fun p => (Te_abs ev hE fun i => hL.lo (p i)).trans_lt ENNReal.ofReal_lt_top⟩
  · have := (s.norm.sigma_factor n).mul_left ‖(((n.factorial : ℝ)⁻¹ : ℝ) : ℂ)‖⁻¹
    refine this.congr fun p => ?_
    rw [norm_mul, inv_mul_cancel_left₀ (norm_ne_zero_iff.2 (f0 n))]
  · have := s.sigma.norm
    exact this.congr fun n => congrArg norm (tsum_mul_left (a := (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ)) (f := fun p : Fin n → F.ι => tm U F y p))
  · rw [Zrep_eq ev hE hL]; unfold Zs; simp only [e]
    rw [s.tsum_sigma]; exact tsum_congr fun n => tsum_mul_left (a := (((n.factorial : ℝ)⁻¹ : ℝ) : ℂ)) (f := fun p : Fin n → F.ι => tm U F y p)
end gen
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
theorem ind0 {M : PM} {g : ℝ} (L : Label M g) [IsEmpty L.nF] (ω G s) : L.ind ω G s = 1 := by
  unfold Label.ind; simp
lemma kz0 {S : Type} [Fintype S] [LinearOrder S] {Y : FH.AR.Sys S} (Z : Finset (S × Fin J)) (ω : Y.Ω) : 0 ≤ FH.AR.kZ 18 1 J Z ω := by
  have hT := FH.AR.Tfail_nonneg (Y := Y) (β := J * 1) (by positivity) ω
  unfold FH.AR.kZ
  have : (0:ℤ) ≤ ⌈(18:ℝ) * (FH.AR.dtot ω + FH.AR.Tfail (J * 1) ω / 1)⌉ := Int.ceil_nonneg (by positivity)
  have : (0:ℝ) ≤ (⌈(18:ℝ) * (FH.AR.dtot ω + FH.AR.Tfail (J * 1) ω / 1)⌉ : ℝ) := by exact_mod_cast this
  positivity
/-- **the primitive labels are labels**, for `|y| ≤ y_*` -/
theorem F0_lo {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (hτ : 0 < D.τ) (hg : 0 ≤ D.g) {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ) {y : Fld} (hy : ‖y‖ ≤ ysF) (Z : (famC (F0B b ε P hor d J κ g)).ι) : LO (M := pmC d J P hor) (mGB d J) agB y ((famC (F0B b ε P hor d J κ g)).lab Z) := by
  classical
  haveI := F0B_prob (P := P) (J := J) (d := d) (hor := hor) b ε κ g Z
  let L := (famC (F0B b ε P hor d J κ g)).lab Z
  haveI : IsProbabilityMeasure L.π₀ := F0B_prob b ε P hor d J κ g Z
  haveI : IsEmpty L.nF := inferInstanceAs (IsEmpty Empty)
  haveI : ∀ i : L.nF, IsProbabilityMeasure ((pmC d J P hor).trLaw (L.x i) (L.r i) ((pmC d J P hor).nT g (L.r i))) := fun i => isEmptyElim i
  refine ⟨?_, marks_m b ε hor P κ g Z, F0B_inside b ε P hor d J κ g Z, ENNReal.toReal_nonneg, fun p => if cfg b ε hor d J Z.1 p.2.1.1 then f0 b ε P hor d J κ Z.1 p.1.1.1 p.2.1.1 y else 0, ?_, ae_of_all _ fun θ => ⟨fun ω G => rfl, fun ω G => ?_, fun p q h => ?_⟩⟩
  · show IsProbabilityMeasure L.π; unfold Label.π; infer_instance
  · exact (f0_jm b ε hor P κ Z.1 y).comp ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_fst.comp (measurable_fst.comp measurable_snd)))
  · exact (F0B_le b ε P hor d J hτ hg κ g Z ω G θ.1 θ.2 hy).trans (mul_le_of_le_one_right ENNReal.toReal_nonneg (Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hκ (kz0 _ _)))))
  · exact f_reads b ε hor P κ Z.1 h.1 θ.1.1 y
theorem F0_LS {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (hτ : 0 < D.τ) (hg : 0 ≤ D.g) {κ : ℝ} (hκ : 0 ≤ κ) (g : ℝ) {y : Fld} (hy : ‖y‖ ≤ ysF) : LS (M := pmC d J P hor) (mGB d J) agB y (famC (F0B b ε P hor d J κ g)).lab := by
  classical
  refine ⟨F0_lo b ε P hor hτ hg hκ g hy, ?_⟩
  haveI : Finite (famC (F0B b ε P hor d J κ g)).ι := inferInstanceAs (Finite {Z : Finset (Sl d × Fin J) // _})
  haveI := Fintype.ofFinite (famC (F0B b ε P hor d J κ g)).ι
  rw [tsum_fintype]; exact ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top
/-- **absolute convergence at stage 0**: all complex fields `|y| ≤ 1/8`, all `ε`, `μ`, `ν`, `d`, `J ≥ 1`, `0 ≤ g ≤ 1` -/
theorem abs0 {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (hτ : 0 < D.τ) (hg : 0 ≤ D.g) (hP : 0 ≤ P.τ) {κ : ℝ} (hκ : 0 ≤ κ) {g : ℝ} (g0 : 0 ≤ g) (g1 : g ≤ 1) {y : Fld} (hy : ‖y‖ ≤ 1 / 8) :
    AbsC (Pot.zero (pmC d J P hor)) (famC (F0B b ε P hor d J κ g)) y := by
  have md := md5C (d := d) (J := J) hP hor g0 g1 (le_refl (1 / 8 : ℝ))
  obtain ⟨K, h⟩ := md.eo hy
  have e : (fun ω G => (pmC d J P hor).w y ω * Complex.exp ((Pot.zero (pmC d J P hor)).tot y ω G)) = fun ω (_ : ML (pmC d J P hor)) => (pmC d J P hor).w y ω := funext fun ω => funext fun G => by
    have : (Pot.zero (pmC d J P hor)).tot y ω G = 0 := by
      haveI : IsEmpty (Pot.zero (pmC d J P hor)).ι := inferInstanceAs (IsEmpty Empty)
      exact tsum_empty
    rw [this, Complex.exp_zero, mul_one]
  exact absC md.ev (K := K) (e ▸ h) (F0_LS b ε P hor hτ hg hκ g hy)
end FH.PF
#print axioms FH.PF.abs0
#print axioms FH.PF.absC
#print axioms FH.PF.F0_lo

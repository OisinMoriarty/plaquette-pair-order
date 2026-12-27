/-
FH.W15_Final. (A2), jet form: **`V84Z.zex Z = W16.wordJ`** for a source with the data `WD` (letters of finite weighted mass, slopes only
measurable in time, diagonal densities). Every coefficient of the exact jet is the word expansion. No axioms, no `sorry`.
-/
import FH.W15_Word2
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.W16
open FH.AR (Simp simp_meas)
noncomputable section
namespace FH.W15
open Classical FH.V84T FH.V84Z FH.C FH.C86Z FH.W13 FH.W14
variable {n : Type} [Fintype n] [DecidableEq n] {T X E : Type} [Fintype T] [Fintype X] [Fintype E] {ι : Type} [Countable ι]
variable {Z : Src n T X E} {x : Fin 4 → Coord T X E} {a : n → ℝ} {M : ι → Matrix n n ℂ} {w0 : ι → ℂ} {c : ℝ → ι → E → ℂ} {N : X → n → ℝ} {C : ι → ℝ}

theorem sep_hol (f : Fin 4 → ℂ → ℂ) (hf : ∀ i, Differentiable ℂ (f i)) (r : ℝ) : Hol r (sep f) := by
  have : ∀ S : Finset (Fin 4), Hol r fun y => ∏ i ∈ S, f i (y i) := fun S => by
    induction S using Finset.induction_on with
    | empty => simpa using hol_const 1
    | insert a S ha ih =>
      simp only [Finset.prod_insert ha]
      exact ((hf a).comp (differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 4 => ℂ) a)).differentiableOn.mul ih
  exact this Finset.univ

/-- the density factor `Π (1 + y_i f_i)` has the jet of the exponential weight -/
theorem tj_weight (x : Fin 4 → Coord T X E) (f : Coord T X E → ℂ) : Tj x 1 (fun y => ∏ i : Fin 4, (1 + y i * f (x i))) (FH.C86Z.weight f 0) := by
  have h1 := (((Tj.lin (x := x) one_pos f).expZ one_pos).smul one_pos (Complex.exp (∑ a, (0 : Coord T X E → ℂ) a * f a)))
  refine ⟨sep_hol (fun i z => 1 + z * f (x i)) (fun i => by fun_prop) 1, fun s => ?_⟩
  rw [FH.C86Z.weight, ← h1.cf s]
  have e1 : (fun y : Fld => Complex.exp (∑ a, (0 : Coord T X E → ℂ) a * f a) * Complex.exp (∑ i, y i * f (x i))) = sep fun i z => Complex.exp (z * f (x i)) := by
    funext y; unfold sep; rw [← Complex.exp_sum]; simp
  have e2 : (fun y : Fld => ∏ i : Fin 4, (1 + y i * f (x i))) = sep fun i z => 1 + z * f (x i) := rfl
  rw [e1, e2, D_sep, D_sep]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · have d1 : HasDerivAt (fun z : ℂ => 1 + z * f (x i)) (f (x i)) 0 := by simpa using ((hasDerivAt_id (0:ℂ)).mul_const (f (x i))).const_add 1
    have d2 : HasDerivAt (fun z : ℂ => Complex.exp (z * f (x i))) (f (x i)) 0 := by simpa using ((hasDerivAt_id (0:ℂ)).mul_const (f (x i))).cexp
    exact d1.deriv.trans d2.deriv.symm
  · simp

theorem tj_event (x : Fin 4 → Coord T X E) (w0 : ι → ℂ) (c : ℝ → ι → E → ℂ) (r : ℝ) (l : ι) :
    Tj x 1 (fun y => ev x w0 c y r l) (eventJ (w0 l) (c r l) 0 : Jet (Coord T X E)) := by
  have h := (Tj.const (x := x) one_pos (w0 l + ∑ e, (0 : Coord T X E → ℂ) (.inr e) * c r l e)).add one_pos (Tj.lin (x := x) one_pos (eventOnly (T := T) (X := X) (c r l)))
  exact h.congr one_pos fun y _ => by simp [ev]

theorem tj_word (x : Fin 4 → Coord T X E) {m : ℕ} (l : Fin m → ι) (u : Fin m → ℝ) :
    Tj x 1 (fun y => Phi Z x a M w0 c N y l u) (∑ γ : Fin (m+1) → n, if γ 0 = γ (Fin.last m) then wordF Z.β a M w0 c N Z.s l u γ else 0) := by
  unfold Phi
  refine Tj.sum one_pos _ fun γ _ => ?_
  split_ifs with hc
  · have h1 := (Tj.const (x := x) one_pos (wmat Z.β a M l u γ)).mul one_pos ((Tj.prod one_pos Finset.univ fun j _ => tj_event x w0 c (u j) (l j)).mul one_pos
      (tj_weight x (exposure fun t b => (N b (γ (cnt u (Z.s t))) : ℂ))))
    refine h1.congr one_pos fun y _ => ?_
    dsimp only
    congr 2
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold nb bt
    rcases x i with ⟨t,b⟩ | e <;> rfl
  · exact Tj.zero one_pos

/-! ## uniform bounds -/
theorem tLR {β : ℝ} (hβ : 0 ≤ β) {m : ℕ} {u : Fin m → ℝ} (hu : u ∈ Simp m β) (j) : |FH.W16.tR β u j - tL u j| ≤ β := by
  have h1 : 0 ≤ FH.W16.tR β u j ∧ FH.W16.tR β u j ≤ β := by unfold FH.W16.tR; split_ifs; exacts [⟨(hu.1 _).1.le, (hu.1 _).2.le⟩, ⟨hβ, le_rfl⟩]
  have h2 : 0 ≤ tL u j ∧ tL u j ≤ β := by unfold tL; split_ifs; exacts [⟨(hu.1 _).1.le, (hu.1 _).2.le⟩, ⟨le_rfl, hβ⟩]
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem Phi_bd (h : WD Z a M w0 c N C) (hZ : Z.Ok) (x : Fin 4 → Coord T X E) : ∃ K Q : ℝ, 0 ≤ K ∧ 0 ≤ Q ∧ ∀ y ∈ Bl 1, ∀ (m : ℕ) (l : Fin m → ι), ∀ u ∈ Simp m Z.β,
    ‖Phi Z x a M w0 c N y l u‖ ≤ K * Q ^ m * ∏ j, (5 * C (l j) * mn (M (l j))) := by
  have b0 := hZ.pos.le
  let A : ℝ := ∑ κ, |a κ|
  let e : ℝ := Real.exp (Z.β * A)
  let G : ℝ := 1 + ∑ i, ∑ κ, ‖nb x N i κ‖
  have A0 : 0 ≤ A := by positivity
  have G0 : 0 ≤ G := by positivity
  let q : ℝ := Fintype.card n * e
  have q0 : 0 ≤ q := by positivity
  refine ⟨q * G ^ 4, q, by positivity, q0, fun y hy m l u hu => ?_⟩
  have m0 : ∀ l, 0 ≤ 5 * C l * mn (M l) := fun l => by have := h.C0 l; have := mn_nn (M l); positivity
  have one : ∀ γ : Fin (m+1) → n, ‖if γ 0 = γ (Fin.last m) then wmat Z.β a M l u γ * ((∏ j, ev x w0 c y (u j) (l j)) * ∏ i : Fin 4, (1 + y i * nb x N i (γ (cnt u (bt Z x i))))) else 0‖ ≤
      e ^ (m+1) * G ^ 4 * ∏ j, (5 * C (l j) * mn (M (l j))) := fun γ => by
    split_ifs
    · have h1 : ‖Complex.exp (-((∑ j, (FH.W16.tR Z.β u j - tL u j) * a (γ j) : ℝ) : ℂ))‖ ≤ e ^ (m+1) := by
        rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
        refine Real.exp_le_exp.2 ((neg_le_abs _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_))
        refine (Finset.sum_le_sum fun j _ => show _ ≤ Z.β * A from ?_).trans (by simp)
        rw [abs_mul]
        exact mul_le_mul (tLR b0 hu j) (Finset.single_le_sum (f := fun κ => |a κ|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)) (abs_nonneg _) b0
      have h2 : ‖(∏ j : Fin m, M (l j) (γ j.succ) (γ j.castSucc)) * ∏ j, ev x w0 c y (u j) (l j)‖ ≤ ∏ j, (5 * C (l j) * mn (M (l j))) := by
        rw [← Finset.prod_mul_distrib, norm_prod]
        refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
        rw [norm_mul, mul_comm]
        exact mul_le_mul (ev_le h hy _ _) (ent_le _ _ _) (norm_nonneg _) (by have := h.C0 (l j); positivity)
      have h3 : ‖∏ i : Fin 4, (1 + y i * nb x N i (γ (cnt u (bt Z x i))))‖ ≤ G ^ 4 := by
        rw [norm_prod]
        refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => show _ ≤ G from ?_).trans (by simp)
        refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
        rw [norm_mul]
        refine (mul_le_of_le_one_left (norm_nonneg _) (y_le hy i)).trans ?_
        exact (Finset.single_le_sum (f := fun κ => ‖nb x N i κ‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)).trans
          (Finset.single_le_sum (f := fun i => ∑ κ, ‖nb x N i κ‖) (fun _ _ => by positivity) (Finset.mem_univ i))
      have pr : wmat Z.β a M l u γ * ((∏ j, ev x w0 c y (u j) (l j)) * ∏ i : Fin 4, (1 + y i * nb x N i (γ (cnt u (bt Z x i))))) =
          Complex.exp (-((∑ j, (FH.W16.tR Z.β u j - tL u j) * a (γ j) : ℝ) : ℂ)) * (∏ i : Fin 4, (1 + y i * nb x N i (γ (cnt u (bt Z x i))))) *
          ((∏ j : Fin m, M (l j) (γ j.succ) (γ j.castSucc)) * ∏ j, ev x w0 c y (u j) (l j)) := by rw [wmat]; ring
      rw [pr, norm_mul, norm_mul]
      exact mul_le_mul (mul_le_mul h1 h3 (norm_nonneg _) (by positivity)) h2 (norm_nonneg _) (by positivity)
    · rw [norm_zero]; exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => m0 _)
  unfold Phi
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun γ _ => one γ).trans (le_of_eq ?_))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  simp only [q]; push_cast; ring

/-- the word expansion as a jet, with its function -/
theorem word_jet (h : WD Z a M w0 c N C) (hZ : Z.Ok) (x : Fin 4 → Coord T X E) :
    Tj x 1 (fun y => ∑' m : ℕ, ∑' l : Fin m → ι, ∫ u in Simp m Z.β, Phi Z x a M w0 c N y l u) (wordJ Z.β a M w0 c N Z.s) := by
  have b0 := hZ.pos.le
  obtain ⟨K, Q, K0, Q0, hb⟩ := Phi_bd h hZ x
  let μ : ι → ℝ := fun l => 5 * C l * mn (M l)
  have m0 : ∀ l, 0 ≤ μ l := fun l => by have := h.C0 l; have := mn_nn (M l); positivity
  have sμ : Summable μ := by
    have : μ = fun l => ∑ i, ∑ j, 5 * (C l * ‖M l i j‖) := by
      funext l; simp only [μ, mn, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [this]; exact summable_sum fun i _ => summable_sum fun j _ => (h.sm i j).mul_left _
  have ws := fun m => word_sum (T := 0) (H := fun _ (_ : ι) => (0:ℂ)) (m := μ) ⟨fun i => ⟨stronglyMeasurable_const, fun _ _ _ => by simpa using m0 i⟩, m0, sμ⟩ m
  have p0 : ∀ m (l : Fin m → ι), 0 ≤ ∏ j, μ (l j) := fun m l => Finset.prod_nonneg fun _ _ => m0 _
  let J : (m : ℕ) → (Fin m → ι) → (Fin m → ℝ) → Jet (Coord T X E) := fun m l u => ∑ γ : Fin (m+1) → n, if γ 0 = γ (Fin.last m) then wordF Z.β a M w0 c N Z.s l u γ else 0
  have vol : ∀ m : ℕ, ∫ u in Simp m Z.β, (1:ℝ) = Z.β ^ m / m.factorial := fun m => FH.PD.simp_vol m b0
  have t1 : ∀ m (l : Fin m → ι), Tj x 1 (fun y => ∫ u in Simp m Z.β, Phi Z x a M w0 c N y l u) (intJ ((volume : Measure (Fin m → ℝ)).restrict (Simp m Z.β)) (J m l)) := fun m l =>
    (Tj.int (b := fun _ => K * Q ^ m * ∏ j, μ (l j)) one_pos (ae_of_all _ fun u => tj_word x l u) (fun y hy => Phi_meas h hZ hy l)
      (by filter_upwards [ae_restrict_mem (simp_meas _ _)] with u hu; exact fun y hy => hb y hy m l u hu) (integrableOn_const (simp_fin m Z.β).ne)).1
  have b1 : ∀ m (l : Fin m → ι), ∀ y ∈ Bl 1, ‖∫ u in Simp m Z.β, Phi Z x a M w0 c N y l u‖ ≤ (K * Q ^ m * (Z.β ^ m / m.factorial)) * ∏ j, μ (l j) := fun m l y hy => by
    refine (norm_integral_le_of_norm_le (g := fun _ => (K * Q ^ m * ∏ j, μ (l j)) * 1) (integrableOn_const (simp_fin m Z.β).ne)
      (by filter_upwards [ae_restrict_mem (simp_meas _ _)] with u hu; rw [mul_one]; exact hb y hy m l u hu)).trans (le_of_eq ?_)
    rw [integral_const_mul, vol]; ring
  have t2 : ∀ m, Tj x 1 (fun y => ∑' l : Fin m → ι, ∫ u in Simp m Z.β, Phi Z x a M w0 c N y l u) (sumJ fun l : Fin m → ι => intJ ((volume : Measure (Fin m → ℝ)).restrict (Simp m Z.β)) (J m l)) := fun m =>
    (Tj.tsum one_pos (t1 m) (b1 m) ((ws m).summable.mul_left _)).1
  have b2 : ∀ m : ℕ, ∀ y ∈ Bl 1, ‖∑' l : Fin m → ι, ∫ u in Simp m Z.β, Phi Z x a M w0 c N y l u‖ ≤ K * ((Q * Z.β * ∑' l, μ l) ^ m / m.factorial) := fun m y hy => by
    refine (tsum_of_norm_bounded ((ws m).mul_left _) fun l => b1 m l y hy).trans (le_of_eq ?_)
    rw [mul_pow, mul_pow]; ring
  have t3 := (Tj.tsum one_pos t2 b2 ((Real.summable_pow_div_factorial _).mul_left K)).1
  have e : (sumJ fun m => sumJ fun l : Fin m → ι => intJ ((volume : Measure (Fin m → ℝ)).restrict (Simp m Z.β)) (J m l)) = wordJ Z.β a M w0 c N Z.s := by
    funext s
    unfold sumJ intJ wordJ
    refine tsum_congr fun m => tsum_congr fun l => integral_congr_ae (ae_of_all _ fun u => ?_)
    show (J m l u) s = _
    simp only [J, Jet.sum_cf]
    exact Finset.sum_congr rfl fun γ _ => by split_ifs <;> rfl
  rwa [e] at t3

/-- **the exact jet is the word expansion** -/
theorem zex_word [Nonempty (Coord T X E)] (h : WD Z a M w0 c N C) (hZ : Z.Ok) : zex Z = wordJ Z.β a M w0 c N Z.s :=
  Tj.uniq fun x => ⟨1, one_pos, psi Z x, psi_jet hZ x, (word_jet h hZ x).congr one_pos fun y hy => (psi_word h hZ hy).symm⟩
#print axioms zex_word
end FH.W15

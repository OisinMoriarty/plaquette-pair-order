/-
FH.W15_Word. (A2), function form: **the ordered trace with probe strengths is a sum over words about the diagonal evolution**.
`WD`: the data, `-Y = -diag a + Σ_l w0 l • M l`, `O r e = Σ_l c r l e • M l` entrywise, `c` only measurable in `r`, `|w0 l|, |c r l e| ≤ C l`,
`Σ_l C l |M l i j| < ∞`, diagonal densities. `psi_word`: `psi Z x y = Σ_n Σ_l ∫_{ordered times} Φ`. No axioms, no `sorry`.
-/
import FH.W15_Path
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.W16
open FH.AR (Simp simp_meas)
noncomputable section
namespace FH.W15
open Classical FH.V84T FH.V84Z FH.C FH.C86Z FH.W13 FH.W14
variable {n : Type} [Fintype n] [DecidableEq n] {T X E : Type} [Fintype T] [Fintype X] [Fintype E] {ι : Type} [Countable ι]

structure WD (Z : Src n T X E) (a : n → ℝ) (M : ι → Matrix n n ℂ) (w0 : ι → ℂ) (c : ℝ → ι → E → ℂ) (N : X → n → ℝ) (C : ι → ℝ) : Prop where
  dn : ∀ x, Z.N x = diagonal fun κ => (N x κ : ℂ)
  ym : ∀ i j, HasSum (fun l => w0 l * M l i j) ((-Z.Y + diagonal fun κ => (a κ : ℂ)) i j)
  om : ∀ r e i j, HasSum (fun l => c r l e * M l i j) (Z.O r e i j)
  cm : ∀ l e, Measurable fun r => c r l e
  wb : ∀ l, ‖w0 l‖ ≤ C l
  cb : ∀ r l e, ‖c r l e‖ ≤ C l
  sm : ∀ i j, Summable fun l => C l * ‖M l i j‖

variable (Z : Src n T X E) (x : Fin 4 → Coord T X E) (a : n → ℝ) (M : ι → Matrix n n ℂ) (w0 : ι → ℂ) (c : ℝ → ι → E → ℂ) (N : X → n → ℝ)
/-- probed weight of a letter -/
def ev (y : Fld) (r : ℝ) (l : ι) : ℂ := w0 l + ∑ k, y k * eventOnly (T := T) (X := X) (c r l) (x k)
/-- density of a slot -/
def nb (i : Fin 4) (κ : n) : ℂ := match x i with | .inl (_,b) => (N b κ : ℂ) | .inr _ => 0
/-- integrand of a word -/
def Phi (y : Fld) {m : ℕ} (l : Fin m → ι) (u : Fin m → ℝ) : ℂ := ∑ γ : Fin (m+1) → n, if γ 0 = γ (Fin.last m) then
  wmat Z.β a M l u γ * ((∏ j, ev x w0 c y (u j) (l j)) * ∏ i : Fin 4, (1 + y i * nb x N i (γ (cnt u (bt Z x i))))) else 0
/-- slopes on `(0,β]` -/
def cut (β : ℝ) {α : Type*} [Zero α] (f : ℝ → α) (r : ℝ) : α := if 0 < r ∧ r ≤ β then f r else 0
theorem cut_in {β r : ℝ} {α : Type*} [Zero α] {f : ℝ → α} (h : 0 < r ∧ r ≤ β) : cut β f r = f r := if_pos h
theorem cut_out {β r : ℝ} {α : Type*} [Zero α] {f : ℝ → α} (h : ¬ (0 < r ∧ r ≤ β)) : cut β f r = 0 := if_neg h
theorem cut_set (β : ℝ) : MeasurableSet {r : ℝ | 0 < r ∧ r ≤ β} := measurableSet_Ioc

attribute [-instance] instTopologicalSpaceMatrix
attribute [local instance] FH.AR.nrg FH.AR.nal FH.AR.nalR FH.AR.cpl

/-- weighted entry sum -/
def nm (A : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖ * ‖(Matrix.single i j (1:ℂ) : Matrix n n ℂ)‖
theorem le_nm (A : Matrix n n ℂ) : ‖A‖ ≤ nm A := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  have : Matrix.single i j (A i j) = (A i j) • (Matrix.single i j (1:ℂ) : Matrix n n ℂ) := by rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [this]; exact norm_smul_le _ _
theorem sm_ent {Ω : Type*} [MeasurableSpace Ω] {F : Ω → Matrix n n ℂ} (h : ∀ i j, Measurable fun ω => F ω i j) : StronglyMeasurable F := by
  have e : F = fun ω => ∑ i, ∑ j, F ω i j • (Matrix.single i j (1:ℂ) : Matrix n n ℂ) := by
    funext ω
    conv_lhs => rw [Matrix.matrix_eq_sum_single (F ω)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [e]
  exact Finset.stronglyMeasurable_fun_sum _ fun i _ => Finset.stronglyMeasurable_fun_sum _ fun j _ => (h i j).stronglyMeasurable.smul_const _

/-- the trace as a continuous functional -/
def trC : Matrix n n ℂ →L[ℝ] ℂ := ∑ i, FH.AR.ent i i
theorem trC_apply (A : Matrix n n ℂ) : trC A = A.trace := by
  unfold trC; rw [ContinuousLinearMap.sum_apply]; rfl

variable {Z x a M w0 c N}

/-- events after `β` do not count -/
theorem simp_off {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : ℕ} {β T : ℝ} (h : β ≤ T) {f : (Fin m → ℝ) → F} (h0 : ∀ u, (∃ j, β < u j) → f u = 0) :
    ∫ u in Simp m T, f u = ∫ u in Simp m β, f u := by
  rw [← integral_indicator (simp_meas _ _), ← integral_indicator (simp_meas _ _)]
  have t2 : ∀ᵐ r : Fin m → ℝ, ∀ a : Fin m, r a ≠ β := by
    rw [ae_all_iff]; intro a
    exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin m => (volume : Measure ℝ)) a).ae (p := fun x => x ≠ β) (by rw [ae_iff]; simp)
  refine integral_congr_ae ?_
  filter_upwards [t2] with u hu
  by_cases k : ∃ j, β < u j
  · obtain ⟨j, hj⟩ := k
    rw [Set.indicator_of_notMem (show u ∉ Simp m β from fun h => absurd (h.1 j).2 (not_lt.2 hj.le))]
    by_cases k' : u ∈ Simp m T
    · rw [Set.indicator_of_mem k', h0 u ⟨j, hj⟩]
    · rw [Set.indicator_of_notMem k']
  · push_neg at k
    have e : u ∈ Simp m T ↔ u ∈ Simp m β := ⟨fun h => ⟨fun j => ⟨(h.1 j).1, lt_of_le_of_ne (k j) (hu j)⟩, h.2⟩, fun h' => ⟨fun j => ⟨(h'.1 j).1, (h'.1 j).2.trans_le h⟩, h'.2⟩⟩
    by_cases k' : u ∈ Simp m T
    · rw [Set.indicator_of_mem k', Set.indicator_of_mem (e.1 k')]
    · rw [Set.indicator_of_notMem k', Set.indicator_of_notMem fun h => k' (e.2 h)]

theorem ck_off {κ : Type*} {K : ℝ → ℝ → Matrix n n ℂ} {H : ℝ → κ → Matrix n n ℂ} {β : ℝ} (h : ∀ r i, β < r → H r i = 0) (m : ℕ) (l : Fin m → κ) (u : Fin m → ℝ) (t : ℝ)
    (hu : ∃ j, β < u j) : ck K H m l u t = 0 := by
  induction m generalizing t with
  | zero => exact hu.choose.elim0
  | succ m ih =>
    show K t _ * H _ _ * ck K H m _ _ _ = 0
    by_cases k : β < u (Fin.last m)
    · rw [h _ _ k]; simp
    · obtain ⟨j, hj⟩ := hu
      rw [ih (Fin.init l) (Fin.init u) _ ?_, mul_zero]
      revert hj
      refine Fin.lastCases (fun hj => absurd hj k) (fun i hi => ⟨i, hi⟩) j

/-- the kernel with ordered events is the ordered product -/
theorem ins_ck (K0 : ℝ → ℝ → Matrix n n ℂ) {q : ℕ} (B : Fin q → Matrix n n ℂ) (b : Fin q → ℝ) (P : ℝ → Matrix n n ℂ) (H : ℝ → Unit → Matrix n n ℂ) (m : ℕ)
    (r : Fin m → ℝ) (hr : StrictMono r) (h0 : ∀ j, 0 ≤ r j) (hP : ∀ j, H (r j) () = P (r j)) {t : ℝ} (ht : ∀ j, r j < t) :
    insW K0 (q+m) (Fin.append B fun j => P (r j)) (Fin.append b r) t 0 = ck (insW K0 q B b) H m (fun _ => ()) r t := by
  induction m generalizing t with
  | zero => rw [app_zero, app_zero]; rfl
  | succ m ih =>
    rw [ins_chain K0 B b P m r hr h0 ht, ih (Fin.init r) (fun i j h => hr (Fin.castSucc_lt_castSucc_iff.2 h)) (fun j => h0 _) (fun j => hP _) (fun j => hr (Fin.castSucc_lt_last j)), ← hP]
    rfl

/-! ## the side of the ordered trace -/
variable (Z x)
def Bs (y : Fld) (i : Fin 4) : Matrix n n ℂ := 1 + y i • Bb Z x i
def Ps (y : Fld) (r : ℝ) : Matrix n n ℂ := ∑ k, y k • Ob Z x k r
def Hs (y : Fld) (r : ℝ) (_ : Unit) : Matrix n n ℂ := cut Z.β (Ps Z x y) r
variable {Z x}

theorem bt_mem (hZ : Z.Ok) (i : Fin 4) : 0 ≤ bt Z x i ∧ bt Z x i ≤ Z.β := by
  refine ⟨?_, (le_abs_self _).trans (bt_ok hZ i)⟩
  unfold bt; rcases x i with ⟨t,b⟩ | e
  · exact (hZ.samp t).1
  · exact le_rfl

theorem Hs_gl (hZ : Z.Ok) (y : Fld) : ∃ p : ℝ, 0 ≤ p ∧ (StronglyMeasurable fun r => Hs Z x y r ()) ∧ ∀ r, ‖Hs Z x y r ()‖ ≤ p := by
  choose q hq using fun k i j => (Ob_ok (Z := Z) (x := x) hZ k i j).2
  have me : ∀ i j, Measurable fun r => Ps Z x y r i j := fun i j => by
    unfold Ps; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Finset.measurable_sum _ fun k _ => (Ob_ok hZ k i j).1.const_mul _
  refine ⟨∑ i, ∑ j, (∑ k, ‖y k‖ * |q k i j|) * ‖(Matrix.single i j (1:ℂ) : Matrix n n ℂ)‖, by positivity, StronglyMeasurable.ite (cut_set _) (sm_ent me) stronglyMeasurable_const, fun r => ?_⟩
  unfold Hs cut
  split_ifs
  · refine (le_nm _).trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    unfold Ps; rw [Matrix.sum_apply]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left ((hq k i j r).trans (le_abs_self _)) (norm_nonneg _)
  · rw [norm_zero]; positivity

theorem lord_sym (hZ : Z.Ok) (y : Fld) (m : ℕ) (σ : Equiv.Perm (Fin m)) (r : Fin m → ℝ) (hr : Function.Injective r) :
    lord Z.β Z.Y (An Z x y m (r ∘ σ)) (tn Z x m (r ∘ σ)) = lord Z.β Z.Y (An Z x y m r) (tn Z x m r) := by
  symm
  let f : Fin (4+m) → Fin (4+m) := Fin.append (Fin.castAdd m) fun j => Fin.natAdd 4 (σ j)
  have f1 : ∀ i, f (Fin.castAdd m i) = Fin.castAdd m i := fun i => Fin.append_left _ _ i
  have f2 : ∀ j, f (Fin.natAdd 4 j) = Fin.natAdd 4 (σ j) := fun j => Fin.append_right _ _ j
  have ft : ∀ p, tn Z x m r (f p) = tn Z x m (r ∘ σ) p := fun p => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · rw [f1]; simp only [tn, Fin.append_left]
    · rw [f2]; simp only [tn, Fin.append_right, Function.comp_apply]
  refine lord_sub hZ.herm Z.β (S := Finset.univ) (S' := Finset.univ) f (by simp) (by simp) (fun p => ?_) (fun p _ => ?_) (fun p _ => ft p) (fun p _ p' _ h => ?_)
  · simp only [Finset.mem_univ, true_and, true_iff]
    refine Fin.addCases (fun i => ⟨_, f1 i⟩) (fun j => ⟨Fin.natAdd 4 (σ.symm j), ?_⟩) p
    rw [f2, Equiv.apply_symm_apply]
  · refine Fin.addCases (fun i => ?_) (fun j => ?_) p
    · rw [f1]; simp only [An, Fin.append_left]
    · rw [f2]; simp only [An, Fin.append_right, Function.comp_apply]
  · rw [key_lt] at h ⊢
    rw [ft, ft]
    rcases h with h | ⟨h1, h2⟩
    · exact Or.inl h
    · refine Or.inr ⟨h1, ?_⟩
      revert h1 h2
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p <;> refine Fin.addCases (fun i' => ?_) (fun j' => ?_) p'
      · intro _ h2; rw [f1, f1]; exact h2
      · intro _ _; rw [f1, f2]; exact Fin.lt_def.2 (by simp; omega)
      · intro _ h2; exact absurd (Fin.lt_def.1 h2) (by simp; omega)
      · intro h1 h2
        simp only [tn, Fin.append_right, Function.comp_apply] at h1
        have := σ.injective (hr h1)
        rw [this] at h2; exact absurd h2 (lt_irrefl _)

theorem term_dn (hZ : Z.Ok) (y : Fld) {p : ℝ} {q : ℝ} (g : Gl (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) q fun _ => p) (m : ℕ) :
    term Z x m y = trC (dn (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) m (Z.β+1)) := by
  have b0 := hZ.pos.le
  have e1 : dn (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) m (Z.β+1) = dk (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) m (fun _ => ()) (Z.β+1) :=
    tsum_eq_single (fun _ => ()) fun b h => absurd (Subsingleton.elim b _) h
  rw [e1, dk_simp g m _ (by linarith), ← trC.integral_comp_comm (ck_int g m _ _ _),
    simp_off (β := Z.β) (by linarith) fun u hu => by rw [ck_off (K := insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (H := Hs Z x y) (β := Z.β) (fun r i h => cut_out fun h' => absurd h'.2 (not_le.2 h)) m _ u _ hu, map_zero]]
  have e2 : ∫ u in Simp m Z.β, trC (ck (insW (V0 Z.β Z.Y) 4 (Bs Z x y) (bt Z x)) (Hs Z x y) m (fun _ => ()) u (Z.β+1)) =
      ∫ u in Simp m Z.β, lord Z.β Z.Y (An Z x y m u) (tn Z x m u) := by
    refine setIntegral_congr_fun (simp_meas _ _) fun u hu => ?_
    show trC _ = _
    rw [trC_apply, lord_ins hZ.herm b0 (4+m) (An Z x y m u) (tn Z x m u) fun p => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) p
      · simp only [tn, Fin.append_left]; exact bt_mem hZ i
      · simp only [tn, Fin.append_right]; exact ⟨(hu.1 j).1.le, (hu.1 j).2.le⟩]
    congr 1
    exact (ins_ck (V0 Z.β Z.Y) (Bs Z x y) (bt Z x) (Ps Z x y) (Hs Z x y) m u hu.2 (fun j => (hu.1 j).1.le) (fun j => cut_in ⟨(hu.1 j).1, (hu.1 j).2.le⟩) (fun j => (hu.1 j).2.trans (by linarith))).symm
  rw [e2]
  have cr : cube Z m = (volume : Measure (Fin m → ℝ)).restrict (Set.univ.pi fun _ => Set.Ioc 0 Z.β) := by
    rw [volume_pi, Measure.restrict_pi_pi]; rfl
  have io : Integrable (fun r => lord Z.β Z.Y (An Z x y m r) (tn Z x m r)) (cube Z m) := by
    simp only [lord_q]; exact integrable_finset_sum _ fun q _ => (G_int hZ m q).const_mul _
  unfold term
  rw [cr] at io ⊢
  rw [cube_simp io fun σ r hr _ => lord_sym hZ y m σ r hr, Complex.real_smul, ← mul_assoc]
  have : (m.factorial : ℂ) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  rw [show (((m.factorial : ℝ)) : ℂ) = (m.factorial : ℂ) by push_cast; rfl, inv_mul_cancel₀ this, one_mul]
#print axioms term_dn
end FH.W15

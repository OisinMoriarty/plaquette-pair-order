/-
V84T. Ordered traces with finitely many insertions at distinct times.
At coinciding times the value is 0; this is a null set of times.
-/
import FH.HX_TL

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.V84T
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} {m : ℕ}

theorem gexp_add (hY : Herm Y) (a b : ℝ) : gexp a Y * gexp b Y = gexp (a+b) Y := by
  unfold gexp
  rw [fcal_mul hY]
  congr 1
  funext x
  rw [← Complex.ofReal_mul, ← Real.exp_add]
  congr 2
  ring

theorem gexp_zero (hY : Herm Y) : gexp 0 Y = 1 := by
  unfold gexp
  rw [show (fun x : ℝ => ((Real.exp (-0*x) : ℝ) : ℂ)) = fun _ => 1 by funext x; simp]
  exact fcal_one hY

theorem gexp_continuous (hY : Herm Y) : Continuous fun s : ℝ => gexp s Y := by
  simp only [gexp_exp hY]
  exact E_c (by fun_prop)

/-- insertion at time s: e^{sY} A e^{-sY} -/
def hz (Y A : Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ := gexp (-s) Y * A * gexp s Y

theorem hz_zero (hY : Herm Y) (A : Matrix n n ℂ) : hz Y A 0 = A := by
  unfold hz; rw [neg_zero, gexp_zero hY, one_mul, mul_one]

theorem hz_continuous (hY : Herm Y) (A : Matrix n n ℂ) : Continuous (hz Y A) := by
  have h := gexp_continuous hY
  exact ((h.comp continuous_neg).matrix_mul continuous_const).matrix_mul h

theorem hz_shift (hY : Herm Y) (A : Matrix n n ℂ) (s c : ℝ) :
    hz Y A (s+c) = gexp (-c) Y * hz Y A s * gexp c Y := by
  unfold hz
  rw [← gexp_add hY s c, show -(s+c) = -c + -s by ring, ← gexp_add hY]
  simp only [mul_assoc]

/-- crossing the seam -/
theorem hz_kms (hY : Herm Y) (A : Matrix n n ℂ) (s β : ℝ) :
    gexp β Y * hz Y A (s+β) = hz Y A s * gexp β Y := by
  rw [hz_shift hY, ← mul_assoc, ← mul_assoc, gexp_add hY, add_neg_cancel, gexp_zero hY, one_mul]

/-- product of the insertions, the first one leftmost -/
def prodz (Y : Matrix n n ℂ) (l : List (Matrix n n ℂ × ℝ)) : Matrix n n ℂ :=
  (l.map fun x => hz Y x.1 x.2).prod

theorem prodz_shift (hY : Herm Y) (c : ℝ) (l : List (Matrix n n ℂ × ℝ)) :
    prodz Y (l.map fun x => (x.1, x.2+c)) = gexp (-c) Y * prodz Y l * gexp c Y := by
  induction l with
  | nil => simp [prodz, gexp_add hY, gexp_zero hY]
  | cons a l ih =>
    simp only [prodz, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, hz_shift hY]
    calc _ = gexp (-c) Y * hz Y a.1 a.2 * (gexp c Y * gexp (-c) Y) *
        (l.map fun x => hz Y x.1 x.2).prod * gexp c Y := by simp only [mul_assoc]
      _ = _ := by rw [gexp_add hY, add_neg_cancel, gexp_zero hY, mul_one]; simp only [mul_assoc]

/-- the unnormalized trace on a circle of length β -/
def tr (β : ℝ) (Y : Matrix n n ℂ) (l : List (Matrix n n ℂ × ℝ)) : ℂ :=
  (gexp β Y * prodz Y l).trace

/-- Time translation. -/
theorem tr_shift (hY : Herm Y) (β c : ℝ) (l : List (Matrix n n ℂ × ℝ)) :
    tr β Y (l.map fun x => (x.1, x.2+c)) = tr β Y l := by
  unfold tr
  rw [prodz_shift hY, ← mul_assoc, ← mul_assoc, gexp_add hY, trace_mul_comm, ← mul_assoc,
    gexp_add hY, show c + (β + -c) = β by ring]

/-- The last insertion may be moved around the circle to the front. -/
theorem tr_rotate (hY : Herm Y) (β : ℝ) (l : List (Matrix n n ℂ × ℝ)) (A : Matrix n n ℂ) (s : ℝ) :
    tr β Y ((A, s+β) :: l) = tr β Y (l ++ [(A, s)]) := by
  unfold tr prodz
  rw [List.map_cons, List.prod_cons, List.map_append, List.prod_append, ← mul_assoc, hz_kms hY]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [mul_assoc, trace_mul_comm, mul_assoc]

/-- one order of m insertions -/
def word (β : ℝ) (Y : Matrix n n ℂ) (A : Fin m → Matrix n n ℂ) (σ : Equiv.Perm (Fin m))
    (t : Fin m → ℝ) : ℂ :=
  tr β Y (List.ofFn fun i => (A (σ i), t (σ i)))

open Classical in
/-- the ordered trace: later times stand to the left -/
def tord (β : ℝ) (Y : Matrix n n ℂ) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) : ℂ :=
  ∑ σ : Equiv.Perm (Fin m), if StrictAnti (t ∘ σ) then word β Y A σ t else 0

theorem order_unique {t : Fin m → ℝ} {σ τ : Equiv.Perm (Fin m)} (h : StrictAnti (t ∘ σ))
    (h' : StrictAnti (t ∘ τ)) : σ = τ := by
  let e : Fin m ≃o Fin m := ⟨σ.trans τ.symm, fun {a b} => by
    have h1 := h.le_iff_ge (a := b) (b := a)
    have h2 := h'.le_iff_ge (a := τ.symm (σ b)) (b := τ.symm (σ a))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
    exact h2.symm.trans h1⟩
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  ext i
  have := congrArg τ (DFunLike.congr_fun he i)
  simpa [e] using congrArg Fin.val this

theorem tord_eq (β : ℝ) (Y : Matrix n n ℂ) (A : Fin m → Matrix n n ℂ) {t : Fin m → ℝ}
    (σ : Equiv.Perm (Fin m)) (h : StrictAnti (t ∘ σ)) : tord β Y A t = word β Y A σ t := by
  classical
  unfold tord
  rw [Finset.sum_eq_single σ, if_pos h]
  · intro τ _ hn
    exact if_neg fun hh => hn (order_unique hh h)
  · exact fun hh => (hh (Finset.mem_univ _)).elim

theorem tord_shift (hY : Herm Y) (β c : ℝ) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) :
    tord β Y A (fun i => t i + c) = tord β Y A t := by
  classical
  unfold tord
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h1 : StrictAnti ((fun i => t i + c) ∘ σ) ↔ StrictAnti (t ∘ σ) := by
    simp only [StrictAnti, Function.comp_apply, add_lt_add_iff_right]
  have h2 : word β Y A σ (fun i => t i + c) = word β Y A σ t := by
    unfold word
    rw [← tr_shift hY β c (List.ofFn fun i => (A (σ i), t (σ i))), List.map_ofFn]
    rfl
  simp only [h1, h2]

theorem word_continuous (hY : Herm Y) (β : ℝ) (A : Fin m → Matrix n n ℂ)
    (σ : Equiv.Perm (Fin m)) : Continuous (word β Y A σ) := by
  unfold word tr prodz
  simp only [List.map_ofFn]
  refine Continuous.matrix_trace (continuous_const.matrix_mul ?_)
  have key : ∀ (k : ℕ) (g : Fin k → (Fin m → ℝ) → Matrix n n ℂ), (∀ i, Continuous (g i)) →
      Continuous fun t => (List.ofFn fun i => g i t).prod := by
    intro k
    induction k with
    | zero => intro g _; simpa using continuous_const
    | succ k ih =>
      intro g hg
      simp only [List.ofFn_succ, List.prod_cons]
      exact (hg 0).matrix_mul (ih _ fun i => hg i.succ)
  exact key m _ fun i => (hz_continuous hY _).comp (continuous_apply _)

theorem tord_measurable (hY : Herm Y) (β : ℝ) (A : Fin m → Matrix n n ℂ) :
    Measurable (tord β Y A) := by
  classical
  unfold tord
  refine Finset.measurable_sum _ fun σ _ => Measurable.ite ?_ (word_continuous hY β A σ).measurable
    measurable_const
  have : {t : Fin m → ℝ | StrictAnti (t ∘ σ)} = ⋂ i, ⋂ j, ⋂ (_ : i < j), {t | t (σ j) < t (σ i)} := by
    ext t; simp [StrictAnti]
  rw [this]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
    measurableSet_lt (measurable_pi_apply _) (measurable_pi_apply _)

/-- One bound for all orders on a bounded set of times. -/
theorem tord_bound (hY : Herm Y) (β T : ℝ) (A : Fin m → Matrix n n ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Fin m → ℝ, (∀ i, |t i| ≤ T) → ‖tord β Y A t‖ ≤ C := by
  classical
  have hK : IsCompact (Set.univ.pi fun _ : Fin m => Set.Icc (-T) T) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  choose C hC using fun σ => hK.exists_bound_of_continuousOn (word_continuous hY β A σ).continuousOn
  refine ⟨∑ σ, |C σ|, Finset.sum_nonneg fun _ _ => abs_nonneg _, fun t ht => ?_⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun σ _ => ?_)
  split
  · exact (hC σ t fun i _ => abs_le.mp (ht i)).trans (le_abs_self _)
  · simp

end FH.V84T
#print axioms FH.V84T.tr_rotate
#print axioms FH.V84T.tord_eq
#print axioms FH.V84T.tord_shift
#print axioms FH.V84T.tord_measurable
#print axioms FH.V84T.tord_bound

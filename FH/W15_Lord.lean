/-
FH.W15_Lord. The ordered trace `V84Z.lord`: it depends only on the insertions that are not the identity (`lord_sub`: another number of
positions, another numbering), it vanishes with a zero insertion, and it is bounded by the product of the norms. No axioms, no `sorry`.
-/
import FH.V84Z_Exact
import FH.W15_Mono
set_option linter.unusedVariables false
open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.W15
open FH.V84T FH.V84Z
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} {m m' : ℕ}

theorem lord_list (β : ℝ) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) :
    lord β Y A t = (gexp β Y * prodz Y ((List.ofFn (srt t)).map fun i => (A i, t i))).trace := by
  rw [List.map_ofFn]; rfl

theorem prodz_only (hY : Herm Y) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) {S : Finset (Fin m)}
    (h : ∀ i ∉ S, A i = 1) (l : List (Fin m)) :
    prodz Y (l.map fun i => (A i, t i)) = prodz Y ((l.filter (· ∈ S)).map fun i => (A i, t i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases hi : i ∈ S
    · rw [List.filter_cons_of_pos (by simpa using hi)]
      simp only [prodz, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]
    · rw [List.filter_cons_of_neg (by simpa using hi), ← ih]
      simp [prodz, h i hi, hz_one hY]

/-- **only the insertions that are not the identity count, and only their order** -/
theorem lord_sub (hY : Herm Y) (β : ℝ) {A : Fin m → Matrix n n ℂ} {t : Fin m → ℝ} {A' : Fin m' → Matrix n n ℂ} {t' : Fin m' → ℝ}
    {S : Finset (Fin m)} {S' : Finset (Fin m')} (f : Fin m' → Fin m) (h : ∀ i ∉ S, A i = 1) (h' : ∀ i ∉ S', A' i = 1)
    (hf : ∀ i, i ∈ S ↔ ∃ j ∈ S', f j = i) (hA : ∀ j ∈ S', A (f j) = A' j) (ht : ∀ j ∈ S', t (f j) = t' j)
    (hk : ∀ i ∈ S', ∀ j ∈ S', key t' i < key t' j → key t (f i) < key t (f j)) : lord β Y A t = lord β Y A' t' := by
  have nd {k : ℕ} (t : Fin k → ℝ) : (List.ofFn (srt t)).Nodup := List.nodup_ofFn.2 (srt t).injective
  have mm {k : ℕ} (t : Fin k → ℝ) (i) : i ∈ List.ofFn (srt t) := by rw [List.mem_ofFn]; exact (srt t).surjective i
  have inj : ∀ i ∈ S', ∀ j ∈ S', f i = f j → i = j := fun i hi j hj e => by
    by_contra hn
    rcases lt_or_gt_of_ne (fun h => hn (key_inj t' h)) with h | h
    · exact absurd (hk i hi j hj h) (by rw [e]; exact lt_irrefl _)
    · exact absurd (hk j hj i hi h) (by rw [e]; exact lt_irrefl _)
  have e : (List.ofFn (srt t)).filter (· ∈ S) = ((List.ofFn (srt t')).filter (· ∈ S')).map f := by
    haveI : IsAntisymm (Fin m) fun i j => key t i < key t j := ⟨fun a b h1 h2 => absurd (h1.trans h2) (lt_irrefl _)⟩
    refine List.eq_of_perm_of_sorted (r := fun i j => key t i < key t j) ?_ ((sorted_list t).filter _) ?_
    · refine (List.perm_ext_iff_of_nodup ((nd t).filter _) (List.Nodup.map_on ?_ ((nd t').filter _))).2 fun i => ?_
      · intro a ha b hb
        exact inj a (by simpa using (List.mem_filter.1 ha).2) b (by simpa using (List.mem_filter.1 hb).2)
      · simp only [List.mem_filter, List.mem_map, mm, true_and, decide_eq_true_eq]
        exact hf i
    · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem ?_ ((sorted_list t').filter _))
      intro a b ha hb hab
      exact hk a (by simpa using (List.mem_filter.1 ha).2) b (by simpa using (List.mem_filter.1 hb).2) hab
  rw [lord_list, lord_list, prodz_only hY A t h, prodz_only hY A' t' h', e, List.map_map]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  have hi : i ∈ S' := by simpa using (List.mem_filter.1 hi).2
  simp only [Function.comp_apply, hA i hi, ht i hi]

theorem lord_zero (β : ℝ) {A : Fin m → Matrix n n ℂ} (t : Fin m → ℝ) {i : Fin m} (h : A i = 0) : lord β Y A t = 0 := by
  have : prodz Y ((List.ofFn (srt t)).map fun i => (A i, t i)) = 0 := by
    unfold prodz
    refine List.prod_eq_zero (List.mem_map.2 ⟨(A i, t i), List.mem_map.2 ⟨i, ?_, rfl⟩, ?_⟩)
    · rw [List.mem_ofFn]; exact (srt t).surjective i
    · simp [hz, h]
  rw [lord_list, this, mul_zero, trace_zero]

/-! ## the bound -/
/-- sum of the absolute values of the entries -/
def mn (A : Matrix n n ℂ) : ℝ := ∑ i, ∑ j, ‖A i j‖
omit [DecidableEq n] in
theorem mn_nn (A : Matrix n n ℂ) : 0 ≤ mn A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
omit [DecidableEq n] in
theorem ent_le (A : Matrix n n ℂ) (i j : n) : ‖A i j‖ ≤ mn A :=
  (Finset.single_le_sum (f := fun j => ‖A i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖A i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
omit [DecidableEq n] in
theorem mn_mul (A B : Matrix n n ℂ) : mn (A * B) ≤ mn A * mn B := by
  have h : ∀ i k, ‖(A * B) i k‖ ≤ ∑ j, ‖A i j‖ * ‖B j k‖ := fun i k => by
    rw [Matrix.mul_apply]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_mul_le _ _)
  calc mn (A * B) ≤ ∑ i, ∑ k, ∑ j, ‖A i j‖ * ‖B j k‖ := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => h i k
    _ = ∑ i, ∑ j, ‖A i j‖ * ∑ k, ‖B j k‖ := Finset.sum_congr rfl fun i _ => by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i, ∑ j, ‖A i j‖ * mn B := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (f := fun j => ∑ k, ‖B j k‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)
    _ = _ := by unfold mn; simp only [Finset.sum_mul]
omit [DecidableEq n] in
theorem mn_ent (A : Matrix n n ℂ) {C : n → n → ℝ} (h : ∀ i j, ‖A i j‖ ≤ C i j) : mn A ≤ ∑ i, ∑ j, C i j :=
  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

theorem gexp_bd (hY : Herm Y) (β : ℝ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ s, |s| ≤ β → mn (gexp s Y) ≤ C := by
  have hc : Continuous fun s : ℝ => mn (gexp s Y) := continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    ((gexp_continuous hY).matrix_elem i j).norm
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -β) (b := β)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨max 1 C, le_max_left _ _, fun s hs => ((le_abs_self _).trans (hC s (abs_le.1 hs))).trans (le_max_right _ _)⟩

theorem list_bd {C : ℝ} (l : List (Matrix n n ℂ × ℝ)) (hC : 1 ≤ C) {β : ℝ} (hg : ∀ s, |s| ≤ β → mn (gexp s Y) ≤ C)
    (hl : ∀ a ∈ l, |a.2| ≤ β) : mn (prodz Y l) ≤ mn (1 : Matrix n n ℂ) * (l.map fun a => C * C * mn a.1).prod := by
  induction l with
  | nil => simp [prodz]
  | cons a l ih =>
    have ih := ih fun b hb => hl b (List.mem_cons_of_mem _ hb)
    have ha := hl a List.mem_cons_self
    have a0 := mn_nn a.1
    have h1 : mn (hz Y a.1 a.2) ≤ C * C * mn a.1 := by
      unfold hz
      have g1 := hg (-a.2) (by rwa [abs_neg])
      have g2 := hg a.2 ha
      calc _ ≤ mn (gexp (-a.2) Y) * mn a.1 * mn (gexp a.2 Y) := (mn_mul _ _).trans (mul_le_mul_of_nonneg_right (mn_mul _ _) (mn_nn _))
        _ ≤ C * mn a.1 * C := mul_le_mul (mul_le_mul_of_nonneg_right g1 a0) g2 (mn_nn _) (by positivity)
        _ = _ := by ring
    simp only [prodz, List.map_cons, List.prod_cons] at ih ⊢
    calc _ ≤ _ := mn_mul _ _
      _ ≤ (C * C * mn a.1) * (mn (1 : Matrix n n ℂ) * (l.map fun a => C * C * mn a.1).prod) := mul_le_mul h1 ih (mn_nn _) (by positivity)
      _ = _ := by ring

theorem lord_bd (hY : Herm Y) (β : ℝ) : ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧ ∀ (m : ℕ) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ), (∀ i, |t i| ≤ β) →
    ‖lord β Y A t‖ ≤ K * ∏ i, (C * mn (A i)) := by
  obtain ⟨C, h1, hg⟩ := gexp_bd hY β
  have b0 := mn_nn (gexp β Y)
  have o0 := mn_nn (1 : Matrix n n ℂ)
  refine ⟨Fintype.card n * (mn (gexp β Y) * mn (1 : Matrix n n ℂ)), C * C, by positivity, by positivity, fun m A t ht => ?_⟩
  rw [lord_list]
  have h2 := list_bd ((List.ofFn (srt t)).map fun i => (A i, t i)) h1 hg (by
    intro a ha; obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha; exact ht i)
  have h3 : (((List.ofFn (srt t)).map fun i => (A i, t i)).map fun a => C * C * mn a.1).prod = ∏ i, (C * C * mn (A i)) := by
    rw [List.map_map, List.map_ofFn, List.prod_ofFn]
    exact Equiv.prod_comp (srt t) fun i => C * C * mn (A i)
  rw [h3] at h2
  calc _ ≤ ∑ i : n, ‖(gexp β Y * prodz Y ((List.ofFn (srt t)).map fun i => (A i, t i))) i i‖ := norm_sum_le _ _
    _ ≤ ∑ i : n, mn (gexp β Y) * (mn (1 : Matrix n n ℂ) * ∏ i, (C * C * mn (A i))) := Finset.sum_le_sum fun i _ =>
        (ent_le _ i i).trans ((mn_mul _ _).trans (mul_le_mul_of_nonneg_left h2 b0))
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-! ## coinciding event times are a null set -/
theorem tie_null {k : ℕ} {a b : Fin k} (h : a ≠ b) : ∀ᵐ r : Fin k → ℝ, r a ≠ r b := by
  let P : Submodule ℝ (Fin k → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) a - LinearMap.proj b)
  have hP : P ≠ ⊤ := fun e => by
    have : (Pi.single a 1 : Fin k → ℝ) ∈ P := e ▸ Submodule.mem_top
    simp [P, Pi.single_eq_of_ne h.symm] at this
  have h0 := Measure.addHaar_submodule (volume : Measure (Fin k → ℝ)) P hP
  rw [ae_iff]
  refine measure_mono_null (fun r hr => ?_) h0
  have : r a = r b := by simpa using hr
  simp [P, this]
#print axioms lord_sub
#print axioms lord_zero
#print axioms lord_bd
#print axioms tie_null
end FH.W15

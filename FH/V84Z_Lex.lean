/-
V84Z_Lex. Ordered traces that are also correct at coinciding sampling times:
ties are ordered by the slot number. Coinciding density samples commute, so
that the choice is immaterial for them; the identity may be inserted at any
time. `V84T.tord` puts 0 at ties and cannot serve for the density moment.
-/
import FH.V84T_Limit
import FH.V84Z_Con

open Matrix MeasureTheory Filter Topology FH.HI FH.HX FH.HX.Pm
noncomputable section
namespace FH.V84Z
open FH.V84T
variable {n : Type} [Fintype n] [DecidableEq n] {Y : Matrix n n ℂ} {m : ℕ}

def key (t : Fin m → ℝ) (i : Fin m) : ℝ ×ₗ Fin m := toLex (-(t i), i)

theorem key_inj (t : Fin m → ℝ) : Function.Injective (key t) := fun _ _ h =>
  (Prod.ext_iff.mp (toLex.injective h)).2

def srt (t : Fin m → ℝ) : Equiv.Perm (Fin m) := Tuple.sort (key t)

theorem srt_mono (t : Fin m → ℝ) : StrictMono (key t ∘ srt t) :=
  (Tuple.monotone_sort (key t)).strictMono_of_injective ((key_inj t).comp (srt t).injective)

/-- lexicographic ordered trace -/
def lord (β : ℝ) (Y : Matrix n n ℂ) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) : ℂ :=
  word β Y A (srt t) t

theorem mono_unique {t : Fin m → ℝ} {σ τ : Equiv.Perm (Fin m)} (h : StrictMono (key t ∘ σ))
    (h' : StrictMono (key t ∘ τ)) : σ = τ := by
  let e : Fin m ≃o Fin m := ⟨σ.trans τ.symm, fun {a b} => by
    have h1 := h.le_iff_le (a := a) (b := b)
    have h2 := h'.le_iff_le (a := τ.symm (σ a)) (b := τ.symm (σ b))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1 h2
    exact h2.symm.trans h1⟩
  have he : e = OrderIso.refl _ := Subsingleton.elim _ _
  ext i
  have := congrArg τ (DFunLike.congr_fun he i)
  simpa [e] using congrArg Fin.val this

theorem key_lt {t : Fin m → ℝ} {i j : Fin m} : key t i < key t j ↔ t j < t i ∨ (t i = t j ∧ i < j) := by
  unfold key
  rw [Prod.Lex.toLex_lt_toLex]
  simp

theorem lord_eq (β : ℝ) (Y : Matrix n n ℂ) (A : Fin m → Matrix n n ℂ) {t : Fin m → ℝ}
    (σ : Equiv.Perm (Fin m)) (h : StrictMono (key t ∘ σ)) : lord β Y A t = word β Y A σ t := by
  rw [lord, mono_unique (srt_mono t) h]

/-- Off ties this is the ordered trace of V84T. -/
theorem lord_tord (β : ℝ) (Y : Matrix n n ℂ) (A : Fin m → Matrix n n ℂ) {t : Fin m → ℝ}
    (ht : Function.Injective t) : lord β Y A t = tord β Y A t := by
  have h : StrictAnti (t ∘ srt t) := fun i j hij => by
    rcases key_lt.mp (srt_mono t hij) with h | h
    · exact h
    · exact absurd (ht h.1) h.2.ne
  rw [tord_eq β Y A _ h, lord]

/-! ### the identity may be moved -/

theorem hz_one (hY : Herm Y) (s : ℝ) : hz Y 1 s = 1 := by
  unfold hz
  rw [mul_one, V84T.gexp_add hY, neg_add_cancel, V84T.gexp_zero hY]

theorem prodz_filter (hY : Herm Y) (A : Fin m → Matrix n n ℂ) (t : Fin m → ℝ) {k : Fin m}
    (hk : A k = 1) (l : List (Fin m)) :
    prodz Y (l.map fun i => (A i, t i)) = prodz Y ((l.filter (· ≠ k)).map fun i => (A i, t i)) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases h : i = k
    · subst h
      rw [List.filter_cons_of_neg (by simp), ← ih]
      simp [prodz, hk, hz_one hY]
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [prodz, List.map_cons, List.prod_cons] at ih ⊢
      rw [ih]

theorem sorted_list (t : Fin m → ℝ) :
    (List.ofFn (srt t)).Pairwise (fun i j => key t i < key t j) :=
  List.pairwise_ofFn.mpr fun _ _ h => srt_mono t h

/-- An identity insertion does not see its own time. -/
theorem lord_move (hY : Herm Y) (β : ℝ) (A : Fin m → Matrix n n ℂ) {k : Fin m} (hk : A k = 1)
    {t t' : Fin m → ℝ} (h : ∀ i ≠ k, t i = t' i) : lord β Y A t = lord β Y A t' := by
  have w (t : Fin m → ℝ) : lord β Y A t = (gexp β Y * prodz Y (((List.ofFn (srt t)).filter
      (· ≠ k)).map fun i => (A i, t i))).trace := by
    rw [← prodz_filter hY A t hk, List.map_ofFn]
    rfl
  have pm (t : Fin m → ℝ) : (List.ofFn (srt t)).Perm (List.finRange m) := by
    rw [List.ofFn_eq_map]
    exact Equiv.Perm.map_finRange_perm _
  have e : (List.ofFn (srt t)).filter (· ≠ k) = (List.ofFn (srt t')).filter (· ≠ k) := by
    haveI : IsAntisymm (Fin m) fun i j => key t i < key t j := ⟨fun a b h1 h2 => absurd (h1.trans h2) (lt_irrefl _)⟩
    refine List.eq_of_perm_of_sorted (r := fun i j => key t i < key t j)
      (((pm t).trans (pm t').symm).filter _) ?_ ?_
    · exact (sorted_list t).filter _
    · refine List.Pairwise.imp_of_mem ?_ ((sorted_list t').filter _)
      intro a b ha hb hab
      have ha' : a ≠ k := by simpa using (List.mem_filter.mp ha).2
      have hb' : b ≠ k := by simpa using (List.mem_filter.mp hb).2
      rw [key_lt] at hab ⊢
      rwa [h a ha', h b hb']
  rw [w t, w t', e]
  congr 3
  refine List.map_congr_left fun i hi => ?_
  have hi' : i ≠ k := by simpa using (List.mem_filter.mp hi).2
  rw [h i hi']

/-- Any number of identity insertions may be moved at once. -/
theorem lord_moves (hY : Herm Y) (β : ℝ) (A : Fin m → Matrix n n ℂ) {t t' : Fin m → ℝ}
    (h : ∀ i, A i = 1 ∨ t i = t' i) : lord β Y A t = lord β Y A t' := by
  classical
  have key : ∀ S : Finset (Fin m), lord β Y A t = lord β Y A fun i => if i ∈ S then t' i else t i := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert k S hk ih =>
      rw [ih]
      rcases h k with h1 | h1
      · refine lord_move hY β A h1 fun i hi => ?_
        simp [Finset.mem_insert, hi]
      · congr 1
        funext i
        by_cases e : i = k
        · subst e; simp [hk, h1]
        · simp [Finset.mem_insert, e]
  simpa using key Finset.univ

/-! ### linearity in every insertion -/

theorem hz_sum {κ : Type*} (s : Finset κ) (c : κ → ℂ) (B : κ → Matrix n n ℂ) (r : ℝ) :
    hz Y (∑ k ∈ s, c k • B k) r = ∑ k ∈ s, c k • hz Y (B k) r := by
  unfold hz
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

theorem prod_expand {κ : Type*} [Fintype κ] (r : ℕ) (c : Fin r → κ → ℂ)
    (B : Fin r → κ → Matrix n n ℂ) :
    (List.ofFn fun i => ∑ k, c i k • B i k).prod =
      ∑ q : Fin r → κ, (∏ i, c i (q i)) • (List.ofFn fun i => B i (q i)).prod := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ih fun i => c i.succ, ← (Fin.consEquiv fun _ => κ).sum_comp,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Fin.consEquiv_apply, List.ofFn_succ, List.prod_cons, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [mul_comm]

/-- Expansion of all insertions at once. The coefficients follow their slot. -/
theorem lord_expand {κ : Type*} [Fintype κ] (β : ℝ) (c : Fin m → κ → ℂ)
    (B : Fin m → κ → Matrix n n ℂ) (t : Fin m → ℝ) :
    lord β Y (fun i => ∑ k, c i k • B i k) t =
      ∑ q : Fin m → κ, (∏ i, c i (q i)) * lord β Y (fun i => B i (q i)) t := by
  set σ := srt t with hs
  have h1 (A : Fin m → Matrix n n ℂ) :
      lord β Y A t = (gexp β Y * (List.ofFn fun i => hz Y (A (σ i)) (t (σ i))).prod).trace := by
    unfold lord word tr prodz
    rw [List.map_ofFn]
    rfl
  simp only [h1, hz_sum]
  rw [prod_expand m (fun i k => c (σ i) k) fun i k => hz Y (B (σ i) k) (t (σ i)), Finset.mul_sum,
    trace_sum, ← (σ.symm.arrowCongr (Equiv.refl κ)).sum_comp]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [mul_smul_comm, trace_smul, smul_eq_mul]
  have e1 : ∏ i, c (σ i) ((σ.symm.arrowCongr (Equiv.refl κ)) q i) = ∏ i, c i (q i) :=
    Equiv.prod_comp σ fun i => c i (q i)
  rw [e1]
  rfl

/-- Two samples at one time give the product in the order of the slots. -/
theorem lord_same (hY : Herm Y) (β s : ℝ) (A B : Matrix n n ℂ) :
    lord β Y ![1, A, 1, B] ![0, s, 0, s] = (gexp β Y * (A * B)).trace := by
  rw [lord_move hY β _ (k := 0) rfl (t' := ![s,s,0,s]) (by intro i hi; fin_cases i <;> simp_all),
    lord_move hY β _ (k := 2) rfl (t' := ![s,s,s,s]) (by intro i hi; fin_cases i <;> simp_all),
    lord_eq β Y _ (1 : Equiv.Perm (Fin 4)) (by
      intro i j h
      refine key_lt.mpr (Or.inr ⟨?_, h⟩)
      fin_cases i <;> fin_cases j <;> rfl)]
  have h2 := tr_shift hY β s [((1 : Matrix n n ℂ),0),(A,0),(1,0),(B,0)]
  simp only [List.map_cons, List.map_nil, zero_add] at h2
  unfold word
  have e : (List.ofFn fun i : Fin 4 => ((![1,A,1,B] : Fin 4 → Matrix n n ℂ) ((1 : Equiv.Perm (Fin 4)) i),
      (![s,s,s,s] : Fin 4 → ℝ) ((1 : Equiv.Perm (Fin 4)) i))) = [(1,s),(A,s),(1,s),(B,s)] := by
    simp [List.ofFn_succ]
  rw [e, h2]
  simp [tr, prodz, V84T.hz_zero hY]

end FH.V84Z
#print axioms FH.V84Z.lord_tord
#print axioms FH.V84Z.lord_move
#print axioms FH.V84Z.lord_expand
#print axioms FH.V84Z.lord_same

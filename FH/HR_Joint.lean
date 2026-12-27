/-
FH.HR_Joint (second encoding of Parts H, I): joint eigenbases of commuting families, existence of lowest vectors in an
invariant subspace, normalised projections.
-/
import FH.HR_Cov

open Matrix
open scoped InnerProductSpace
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.HR
open FH.HI
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma act_zero (A : Matrix n n ℂ) : act A 0 = 0 := by simp [act]
/-- `W` is invariant under `A` -/
def Inv (W : Submodule ℂ (Vec n)) (A : Matrix n n ℂ) : Prop := ∀ v ∈ W, act A v ∈ W

lemma low_abs {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) :
    ∃ (l : ℝ) (v : V), ‖v‖ = 1 ∧ T v = (l:ℂ) • v ∧ ∀ w, l * ‖w‖^2 ≤ (inner ℂ w (T w) : ℂ).re := by
  obtain ⟨k, b, E, hE⟩ := exists_eigenbasis T hT
  have hk : Nonempty (Fin k) := b.toBasis.index_nonempty
  obtain ⟨i0, hi0⟩ := Finite.exists_min E
  refine ⟨E i0, b i0, b.orthonormal.1 i0, hE i0, fun w => ?_⟩
  have e2 : inner ℂ w (T w) = ∑ i, (E i : ℂ) * ((‖inner ℂ (b i) w‖^2 : ℝ) : ℂ) := by
    rw [← b.sum_inner_mul_inner w (T w)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hT, hE, inner_smul_left, Complex.conj_ofReal, ← inner_conj_symm w (b i)]
    have : (starRingEnd ℂ) (inner ℂ (b i) w) * inner ℂ (b i) w = ((‖inner ℂ (b i) w‖^2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← this]; ring
  have e3 : ‖w‖^2 = ∑ i, ‖inner ℂ (b i) w‖^2 := (b.sum_sq_norm_inner_right w).symm
  rw [e2, e3, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Complex.ofReal_mul, Complex.ofReal_re]
  exact mul_le_mul_of_nonneg_right (hi0 i) (sq_nonneg _)

lemma low_sub {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (T : V →ₗ[ℂ] V) (hT : T.IsSymmetric) (W : Submodule ℂ V) (hW : ∀ v ∈ W, T v ∈ W) (h0 : W ≠ ⊥) :
    ∃ (l : ℝ) (v : V), v ∈ W ∧ ‖v‖ = 1 ∧ T v = (l:ℂ) • v ∧ ∀ w ∈ W, l * ‖w‖^2 ≤ (inner ℂ w (T w) : ℂ).re := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr h0
  let T' : W →ₗ[ℂ] W := T.restrict hW
  have hT' : T'.IsSymmetric := fun x y => hT x y
  obtain ⟨l, v, h1, h2, h3⟩ := low_abs T' hT'
  exact ⟨l, v, v.2, h1, congrArg Subtype.val h2, fun w hw => h3 ⟨w, hw⟩⟩
lemma act_sym {A : Matrix n n ℂ} (hA : Herm A) : (toEuclideanLin A).IsSymmetric := by
  intro x y
  show inner ℂ (act A x) y = inner ℂ x (act A y)
  rw [inner_act_left, show Aᴴ = A from hA]

/-- a Hermitian matrix has an eigenvector in every nonzero invariant subspace, with the least value of the form -/
theorem low_eig {W : Submodule ℂ (Vec n)} {A : Matrix n n ℂ} (hA : Herm A) (hW : Inv W A) (h0 : W ≠ ⊥) :
    ∃ (l : ℝ) (v : Vec n), v ∈ W ∧ ‖v‖ = 1 ∧ act A v = (l:ℂ) • v ∧ ∀ w ∈ W, l * ‖w‖^2 ≤ (ev w A).re :=
  low_sub (toEuclideanLin A) (act_sym hA) W hW h0

/-- commuting family closed under adjoints -/
structure CF (𝒯 : Set (Matrix n n ℂ)) : Prop where
  comm : ∀ A ∈ 𝒯, ∀ B ∈ 𝒯, A * B = B * A
  star : ∀ A ∈ 𝒯, Aᴴ ∈ 𝒯
def JE (𝒯 : Set (Matrix n n ℂ)) (v : Vec n) : Prop := ∀ A ∈ 𝒯, ∃ z : ℂ, act A v = z • v

/-- every nonzero invariant subspace contains a joint eigenvector -/
theorem joint_eig {𝒯 : Set (Matrix n n ℂ)} (h𝒯 : CF 𝒯) : ∀ (d : ℕ) (W : Submodule ℂ (Vec n)), Module.finrank ℂ W ≤ d → W ≠ ⊥ →
    (∀ A ∈ 𝒯, Inv W A) → ∃ v ∈ W, ‖v‖ = 1 ∧ JE 𝒯 v := by
  intro d
  induction d with
  | zero => intro W hd h0 _; exact absurd (Submodule.finrank_eq_zero.mp (by omega)) h0
  | succ d ih =>
    intro W hd h0 hW
    by_cases hsc : ∀ A ∈ 𝒯, ∃ z : ℂ, ∀ v ∈ W, act A v = z • v
    · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
      refine ⟨((‖w‖:ℂ)⁻¹) • w, W.smul_mem _ hw, ?_, fun A hA => ?_⟩
      · simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
      · obtain ⟨z, hz⟩ := hsc A hA; exact ⟨z, hz _ (W.smul_mem _ hw)⟩
    · push_neg at hsc
      obtain ⟨A, hA, hns⟩ := hsc
      -- one of the two Hermitian parts is not a scalar on `W`
      have key : ∀ H : Matrix n n ℂ, Herm H → Inv W H → (∀ B ∈ 𝒯, H * B = B * H) →
          (∃ v ∈ W, ‖v‖ = 1 ∧ JE 𝒯 v) ∨ ∃ l : ℝ, ∀ v ∈ W, act H v = (l:ℂ) • v := by
        intro H hH hWH hc
        obtain ⟨l, v, hv, hv1, hve, -⟩ := low_eig hH hWH h0
        by_cases hall : ∀ v ∈ W, act H v = (l:ℂ) • v
        · exact Or.inr ⟨l, hall⟩
        · left
          let W' : Submodule ℂ (Vec n) := W ⊓ LinearMap.ker (toEuclideanLin H - (l:ℂ) • LinearMap.id)
          have mem : ∀ u, u ∈ W' ↔ u ∈ W ∧ act H u = (l:ℂ) • u := by
            intro u; simp only [W', Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
            rfl
          have hlt : W' < W := by
            refine lt_of_le_of_ne inf_le_left fun e => hall fun u hu => ?_
            rw [← e] at hu; exact ((mem u).mp hu).2
          have hf := Submodule.finrank_lt_finrank_of_lt hlt
          have h0' : W' ≠ ⊥ := by
            intro e; have : v ∈ W' := (mem v).mpr ⟨hv, hve⟩
            rw [e, Submodule.mem_bot] at this; rw [this, norm_zero] at hv1; exact zero_ne_one hv1
          obtain ⟨u, hu, hu1, hu2⟩ := ih W' (by omega) h0' (fun B hB u hu => by
            obtain ⟨a, b⟩ := (mem u).mp hu
            refine (mem _).mpr ⟨hW B hB u a, ?_⟩
            rw [← act_mul, hc B hB, act_mul, b, act_vsmul])
          exact ⟨u, ((mem u).mp hu).1, hu1, hu2⟩
      have hAs := h𝒯.star A hA
      have inv1 : Inv W (A + Aᴴ) := fun v hv => by rw [act_add]; exact W.add_mem (hW A hA v hv) (hW _ hAs v hv)
      have inv2 : Inv W (Complex.I • (A - Aᴴ)) := fun v hv => by
        rw [act_smul, act_sub]; exact W.smul_mem _ (W.sub_mem (hW A hA v hv) (hW _ hAs v hv))
      rcases key (A + Aᴴ) (herm_symm A) inv1 (fun B hB => by rw [add_mul, mul_add, h𝒯.comm A hA B hB, h𝒯.comm _ hAs B hB]) with h | ⟨l, h1⟩
      · exact h
      rcases key (Complex.I • (A - Aᴴ)) (by
          unfold Herm; rw [conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose]
          simp only [Complex.star_def, Complex.conj_I, neg_smul]; rw [← smul_neg, neg_sub]) inv2
          (fun B hB => by rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h𝒯.comm A hA B hB, h𝒯.comm _ hAs B hB]) with h | ⟨k, h2⟩
      · exact h
      exfalso
      obtain ⟨v, hv, hne⟩ := hns ((1/2:ℂ) * (l - Complex.I * k))
      apply hne
      have a := h1 v hv; have b := h2 v hv
      rw [act_add] at a; rw [act_smul, act_sub] at b
      have c : act A v = (1/2:ℂ) • ((act A v + act Aᴴ v) + (-Complex.I) • (Complex.I • (act A v - act Aᴴ v))) := by
        rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, add_add_sub_cancel, ← two_smul ℂ, smul_smul]; norm_num
      rw [c, a, b, smul_smul, ← add_smul, smul_smul]; congr 1; ring

/-- **orthonormal basis of joint eigenvectors** of an invariant subspace -/
theorem joint_basis {𝒯 : Set (Matrix n n ℂ)} (h𝒯 : CF 𝒯) (W : Submodule ℂ (Vec n)) (hW : ∀ A ∈ 𝒯, Inv W A) :
    ∃ (k : ℕ) (χ : Fin k → Vec n), Orthonormal ℂ χ ∧ (∀ i, χ i ∈ W ∧ JE 𝒯 (χ i)) ∧ W = Submodule.span ℂ (Set.range χ) := by
  classical
  let P : ℕ → Prop := fun k => ∃ χ : Fin k → Vec n, Orthonormal ℂ χ ∧ ∀ i, χ i ∈ W ∧ JE 𝒯 (χ i)
  have hP0 : P 0 := ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  have hbd : ∀ k, P k → k ≤ Module.finrank ℂ (Vec n) := by
    rintro k ⟨v, hv, -⟩; simpa using hv.linearIndependent.fintype_card_le_finrank
  obtain ⟨k, hk, hmax⟩ : ∃ k, P k ∧ ¬ P (k+1) := by
    by_contra hcon; push_neg at hcon
    have : ∀ k, P k := fun k => Nat.rec hP0 (fun k ih => hcon k ih) k
    exact absurd (hbd _ (this (Module.finrank ℂ (Vec n) + 1))) (by omega)
  obtain ⟨χ, ho, hχ⟩ := hk
  set Sp := Submodule.span ℂ (Set.range χ) with hSp
  have hle : Sp ≤ W := Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (hχ i).1)
  refine ⟨k, χ, ho, hχ, ?_⟩
  by_contra hne
  have hbot : W ⊓ Spᗮ ≠ ⊥ := by
    intro hb
    apply hne
    refine le_antisymm (fun w hw => ?_) hle
    obtain ⟨y, hy, z, hz, hyz⟩ := Sp.exists_add_mem_mem_orthogonal w
    have : z ∈ W ⊓ Spᗮ := ⟨by have : z = w - y := by rw [hyz]; simp
                              rw [this]; exact W.sub_mem hw (hle hy), hz⟩
    rw [hb, Submodule.mem_bot] at this
    rw [hyz, this, add_zero]; exact hy
  have hinv : ∀ A ∈ 𝒯, Inv (W ⊓ Spᗮ) A := by
    rintro A hA v ⟨h1, h2⟩
    refine ⟨hW A hA v h1, ?_⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal] at h2 ⊢
    intro u hu
    refine Submodule.span_induction (p := fun u _ => inner ℂ u (act A v) = (0:ℂ)) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨i, rfl⟩
      obtain ⟨z, hz⟩ := (hχ i).2 _ (h𝒯.star A hA)
      rw [← inner_act, hz, inner_smul_left, h2 _ (Submodule.subset_span ⟨i, rfl⟩), mul_zero]
    · simp
    · intro a b _ _ ha hb; rw [inner_add_left, ha, hb, add_zero]
    · intro c a _ ha; rw [inner_smul_left, ha, mul_zero]
  obtain ⟨w, hw, hw1, hw2⟩ := joint_eig h𝒯 _ (W ⊓ Spᗮ) le_rfl hbot hinv
  have horth : ∀ i, inner ℂ (χ i) w = (0:ℂ) := fun i => (Submodule.mem_orthogonal _ _).mp hw.2 _ (Submodule.subset_span ⟨i, rfl⟩)
  apply hmax
  refine ⟨Fin.snoc χ w, ⟨?_, ?_⟩, ?_⟩
  · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using hw1
    · simpa using ho.1 j
  · intro i j hij
    revert hij
    refine Fin.lastCases ?_ (fun i' => ?_) i <;> refine Fin.lastCases ?_ (fun j' => ?_) j
    · intro h; exact absurd rfl h
    · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]; rw [← inner_conj_symm, horth, map_zero]
    · intro _; simp only [Fin.snoc_last, Fin.snoc_castSucc]; exact horth i'
    · intro h; simp only [Fin.snoc_castSucc]; exact ho.2 (fun e => h (by rw [e]))
  · intro i; refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using ⟨hw.1, hw2⟩
    · simpa using hχ j

/-! ## normalised projections -/
lemma act_vst (v w : Vec n) : act (vst v) w = (inner ℂ v w : ℂ) • v := by
  ext i
  rw [act_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [vst, RCLike.inner_apply]; ring
lemma vst_star (v : Vec n) : (vst v)ᴴ = vst v := by
  ext i j; simp [vst, conjTranspose_apply, mul_comm]
lemma mat_ext {A B : Matrix n n ℂ} (h : ∀ v, act A v = act B v) : A = B := by
  have : toEuclideanLin A = toEuclideanLin B := LinearMap.ext h
  exact toEuclideanLin.injective this
/-- the projection fixes the span -/
lemma pr_fix {k : ℕ} {χ : Fin k → Vec n} (ho : Orthonormal ℂ χ) {v : Vec n} (hv : v ∈ Submodule.span ℂ (Set.range χ)) :
    act (∑ i, vst (χ i)) v = v := by
  refine Submodule.span_induction (p := fun u _ => act (∑ i, vst (χ i)) u = u) ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨j, rfl⟩
    rw [act_sum, Finset.sum_eq_single j]
    · rw [act_vst, orthonormal_iff_ite.mp ho, if_pos rfl, one_smul]
    · intro i _ hi; rw [act_vst, orthonormal_iff_ite.mp ho, if_neg hi, zero_smul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · exact act_zero _
  · intro a b _ _ ha hb; rw [act_vadd, ha, hb]
  · intro c a _ ha; rw [act_vsmul, ha]
/-- two orthonormal families with the same span have the same projection -/
lemma pr_unique {k k' : ℕ} {χ : Fin k → Vec n} {χ' : Fin k' → Vec n} (ho : Orthonormal ℂ χ) (ho' : Orthonormal ℂ χ')
    (h1 : ∀ i, χ i ∈ Submodule.span ℂ (Set.range χ')) (h2 : ∀ i, χ' i ∈ Submodule.span ℂ (Set.range χ)) :
    ∑ i, vst (χ i) = ∑ i, vst (χ' i) := by
  have st : ∀ {k : ℕ} (χ : Fin k → Vec n), (∑ i, vst (χ i))ᴴ = ∑ i, vst (χ i) := by
    intro k χ; rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ => vst_star _
  have mul : ∀ {k k' : ℕ} {χ : Fin k → Vec n} {χ' : Fin k' → Vec n}, Orthonormal ℂ χ' → (∀ i, χ i ∈ Submodule.span ℂ (Set.range χ')) →
      (∑ i, vst (χ' i)) * (∑ i, vst (χ i)) = ∑ i, vst (χ i) := by
    intro k k' χ χ' ho' h
    refine mat_ext fun v => ?_
    rw [act_mul]; refine pr_fix ho' ?_
    rw [act_sum]; refine Submodule.sum_mem _ fun i _ => ?_
    rw [act_vst]; exact Submodule.smul_mem _ _ (h i)
  have a := mul ho' h1
  have b := mul ho h2
  have c := congrArg conjTranspose a
  rw [conjTranspose_mul, st, st, b] at c; exact c.symm
lemma tr_pr {k : ℕ} {χ : Fin k → Vec n} (ho : Orthonormal ℂ χ) : (∑ i, vst (χ i)).trace = k := by
  rw [trace_sum]
  have : ∀ i, (vst (χ i)).trace = 1 := by
    intro i
    have := orthonormal_iff_ite.mp ho i i
    rw [if_pos rfl, PiLp.inner_apply] at this
    rw [← this]; exact Finset.sum_congr rfl fun j _ => by simp [vst, RCLike.inner_apply, mul_comm]
  simp [this]
theorem normProj_unique {G : Set (Vec n)} {ρ ρ' : Matrix n n ℂ} (h : IsNormProj ρ G) (h' : IsNormProj ρ' G) : ρ = ρ' := by
  obtain ⟨d, χ, -, ho, h1, h2, rfl⟩ := h
  obtain ⟨d', χ', -, ho', h1', h2', rfl⟩ := h'
  have e := pr_unique ho ho' (fun i => h2' _ (h1 i)) (fun i => h2 _ (h1' i))
  have t := congrArg trace e
  rw [tr_pr ho, tr_pr ho'] at t
  rw [e, t]
/-- transport by a unitary that maps `G` onto `G'` -/
theorem normProj_conj {G G' : Set (Vec n)} {ρ U : Matrix n n ℂ} (h2 : Uᴴ * U = 1) (h : IsNormProj ρ G)
    (a : ∀ v ∈ G, act U v ∈ G') (b : ∀ v ∈ G', act Uᴴ v ∈ G) : IsNormProj (cj U ρ) G' := by
  have h1 : U * Uᴴ = 1 := mul_eq_one_comm.mp h2
  obtain ⟨d, χ, hd, ho, m1, m2, rfl⟩ := h
  refine ⟨d, fun i => act U (χ i), hd, ?_, fun i => a _ (m1 i), ?_, ?_⟩
  · rw [orthonormal_iff_ite] at ho ⊢
    intro i j; rw [inner_act_left, ← act_mul, h2, act_one, ho]
  · intro v hv
    have := m2 _ (b v hv)
    have e : v = act U (act Uᴴ v) := by rw [← act_mul, h1, act_one]
    rw [e]
    refine Submodule.span_induction (p := fun u _ => act U u ∈ Submodule.span ℂ (Set.range fun i => act U (χ i))) ?_ ?_ ?_ ?_ this
    · rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
    · show act U 0 ∈ _; rw [act_zero]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [act_vadd]; exact Submodule.add_mem _ ha hb
    · intro c a _ ha; rw [act_vsmul]; exact Submodule.smul_mem _ _ ha
  · rw [cj_smul, cj_sum]; congr 1
    refine Finset.sum_congr rfl fun i _ => mat_ext fun v => ?_
    unfold cj; rw [act_mul, act_mul, act_vst, act_vst, act_vsmul, inner_act_left]
#print axioms joint_basis
#print axioms normProj_unique
#print axioms normProj_conj
end FH.HR

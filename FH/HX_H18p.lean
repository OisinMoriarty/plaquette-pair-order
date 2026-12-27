/-
FH.HX_H18p: Lemma H.18 "without failures" (`H_18_pure`), carried over from the electron space by the isometry `lft` (spins on the successful space).
-/
import FH.HX_H18
import FH.HX_I13

open Matrix Filter Topology
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

section W
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
/-- intertwining of product operators -/
lemma lft_int {A : Site L → Matrix Loc Loc ℂ} {o : Site L → Matrix Bool Bool ℂ} (h : ∀ x (b : Bool) t, ∑ t', A x t t' * (vv D b t' : ℂ) = ∑ a, (vv D a t : ℂ) * o x a b) (ψ : Vec (Spin L)) :
    act (prodEmb A) (lft D ψ) = lft D (act (prodEmb o) ψ) := by
  ext t; rw [act_apply]
  show ∑ t' : Fock L, (∏ x, A x (t x) (t' x)) * (∑ s, (∏ x, (vv D (s x) (t' x) : ℂ)) * ψ s) = ∑ s', (∏ x, (vv D (s' x) (t x) : ℂ)) * act (prodEmb o) ψ s'
  have l : ∀ s : Spin L, ∑ t' : Fock L, (∏ x, A x (t x) (t' x)) * (∏ x, (vv D (s x) (t' x) : ℂ)) = ∑ s' : Spin L, (∏ x, (vv D (s' x) (t x) : ℂ)) * (∏ x, o x (s' x) (s x)) := fun s => by
    have a := prod_sum' (L := L) (fun x τ => A x (t x) τ * (vv D (s x) τ : ℂ))
    have b := prod_sum' (L := L) (fun x a => (vv D a (t x) : ℂ) * o x a (s x))
    simp only [Finset.prod_mul_distrib] at a b
    rw [← a, ← b]; exact Finset.prod_congr rfl fun x _ => h x (s x) (t x)
  calc _ = ∑ s, (∑ t' : Fock L, (∏ x, A x (t x) (t' x)) * (∏ x, (vv D (s x) (t' x) : ℂ))) * ψ s := by
        simp only [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t' _ => by ring
    _ = _ := by
        simp only [l]
        have : ∀ s' : Spin L, act (prodEmb o) ψ s' = ∑ s, (∏ x, o x (s' x) (s x)) * ψ s := fun s' => act_apply _ _ _
        simp only [this, Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t' _ => by ring
lemma lft_add (v w : Vec (Spin L)) : lft D (v + w) = lft D v + lft D w := by
  ext t; show ∑ s, _ * (v s + w s) = ∑ s, _ * v s + ∑ s, _ * w s; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun s _ => by ring
lemma lft_smul (z : ℂ) (v : Vec (Spin L)) : lft D (z • v) = z • lft D v := by
  ext t; show ∑ s, _ * (z * v s) = z * ∑ s, _ * v s; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => by ring
lemma lft_zero : lft D (0 : Vec (Spin L)) = 0 := by have := lft_smul (D := D) (0:ℂ) (0 : Vec (Spin L)); simpa using this
/-- `T` on electrons acts as `τ` on spins -/
def Itw (D : Local) (T : FOp L) (τ : SOp L) : Prop := ∀ w, act T (lft D w) = lft D (act τ w)
lemma Itw.mul {T T' : FOp L} {τ τ' : SOp L} (h : Itw D T τ) (h' : Itw D T' τ') : Itw D (T * T') (τ * τ') := fun w => by rw [act_mul, h', h, act_mul]
lemma Itw.add {T T' : FOp L} {τ τ' : SOp L} (h : Itw D T τ) (h' : Itw D T' τ') : Itw D (T + T') (τ + τ') := fun w => by rw [act_add, h', h, act_add, lft_add]
lemma Itw.smul (z : ℂ) {T : FOp L} {τ : SOp L} (h : Itw D T τ) : Itw D (z • T) (z • τ) := fun w => by rw [act_smul, h, act_smul, lft_smul]
lemma Itw.sum {ι : Type*} (s : Finset ι) {T : ι → FOp L} {τ : ι → SOp L} (h : ∀ i, Itw D (T i) (τ i)) : Itw D (∑ i ∈ s, T i) (∑ i ∈ s, τ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro w; simp only [Finset.sum_empty]; have z : ∀ {n : Type} [Fintype n] [DecidableEq n] (v : Vec n), act (0 : Matrix n n ℂ) v = 0 := fun v => by simp [act]
             rw [z, z, lft_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; exact (h a).add ih
include hD
lemma vv_kb (c d b : Bool) (t : Loc) : ∑ t', kb (vv D c) (vv D d) t t' * (vv D b t' : ℂ) = ∑ a, (vv D a t : ℂ) * (if a = c ∧ b = d then 1 else 0 : ℂ) := by
  have o : ∑ t', vv D d t' * vv D b t' = if b = d then 1 else 0 := by
    have h1 := nrm1 hD.unit2; have h2 := nrm1 hD.unit4; have h3 := hD.orth
    have h4 : ∑ s, D.v4 s * D.v2 s = 0 := by rw [← hD.orth]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    cases b <;> cases d <;> simp only [vv, if_true, Bool.false_eq_true, if_false, Bool.true_eq_false] <;> assumption
  have : ∑ t', kb (vv D c) (vv D d) t t' * (vv D b t' : ℂ) = (vv D c t : ℂ) * ((∑ t', vv D d t' * vv D b t' : ℝ):ℂ) := by
    push_cast; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by unfold kb; ring
  rw [this, o, Finset.sum_eq_single c]
  · by_cases h : b = d <;> simp [h]
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h
lemma itw_emb (x : Site L) (c d : Bool) : Itw D (emb x (kb (vv D c) (vv D d)) : FOp L) (emb x fun a b => if a = c ∧ b = d then 1 else 0) := fun w => by
  unfold emb; refine lft_int (fun y b t => ?_) w
  by_cases h : y = x
  · simp only [h, if_true]; exact vv_kb hD c d b t
  · simp only [h, if_false, one_apply]
    rw [Finset.sum_eq_single t, Finset.sum_eq_single b]
    · simp
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro a _ ha; simp [Ne.symm ha]
    · intro h; exact absurd (Finset.mem_univ _) h
lemma itw_b (x : Site L) : Itw D (D.bF x : FOp L) (bS L x) ∧ Itw D (D.bF x : FOp L)ᴴ (bS L x)ᴴ := by
  constructor
  · exact itw_emb hD x false true
  · have e1 : (D.bF x : FOp L)ᴴ = emb x (kb (vv D true) (vv D false)) := by unfold Local.bF; rw [emb_star, kb_star]; rfl
    have e2 : (bS L x)ᴴ = emb x fun a b => if a = true ∧ b = false then (1:ℂ) else 0 := by
      unfold bS; rw [emb_star]; congr 1; ext s s'; cases s <;> cases s' <;> simp [conjTranspose_apply]
    rw [e1, e2]; exact itw_emb hD x true false
lemma itw_B : Itw D (bp D.bF 0 : FOp L) (bp (bS L) 0) ∧ Itw D (bp D.bF 0 : FOp L)ᴴ (bp (bS L) 0)ᴴ := by
  constructor
  · unfold bp; exact (Itw.sum _ fun x => (itw_b hD x).1.smul _).smul _
  · unfold bp; rw [conjTranspose_smul, conjTranspose_sum, conjTranspose_smul, conjTranspose_sum]
    refine (Itw.sum _ fun x => ?_).smul _
    rw [conjTranspose_smul, conjTranspose_smul]; exact (itw_b hD x).2.smul _
lemma itw_K : Itw D (Exch D.bF : FOp L) (HX L) := by
  unfold HX Exch; rw [← neg_smul, ← neg_smul]
  exact (Itw.sum _ fun e => ((itw_b hD _).2.mul (itw_b hD _).1).add ((itw_b hD _).2.mul (itw_b hD _).1)).smul _
omit hD in
/-- eigenvectors and functions -/
lemma fcal_eigv {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : Herm M) (f : ℝ → ℂ) {v : Vec n} {c : ℝ} (h : act M v = (c:ℂ) • v) : act (HI.fcal M f) v = f c • v := by
  have a := fcal_eig hM f (diagonal fun _ => 0) c (by simp)
  by_cases hv : v = 0
  · subst hv; simp [act]
  have X := fcal_eig hM f (vst v) c (by
    ext i j; have := congrArg (fun w : Vec n => w i) h; simp only [act_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [mul_apply, Matrix.smul_apply]; unfold vst; rw [smul_eq_mul, ← mul_assoc, ← this, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring)
  have Y := congrArg (fun T => act T v) X
  simp only [act_mul, act_smul, act_vst, act_vsmul] at Y
  have ne : (inner ℂ v v : ℂ) ≠ 0 := inner_self_ne_zero.mpr hv
  rw [smul_comm] at Y; exact smul_right_injective _ ne Y
omit hD in
/-- eigenvector expansion -/
lemma eig_exp {n : Type} [Fintype n] [DecidableEq n] {τ : Matrix n n ℂ} (hτ : Herm τ) (w : Vec n) : ∃ (c : n → ℂ) (u : n → Vec n) (e : n → ℝ), w = ∑ i, c i • u i ∧ ∀ i, act τ (u i) = (e i : ℂ) • u i := by
  set U := eU τ hτ with hU
  have sing : ∀ (A : Matrix n n ℂ) (i j : n), act A (EuclideanSpace.single i (1:ℂ)) j = A j i := fun A i j => by
    rw [act_apply, Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  refine ⟨fun i => act Uᴴ w i, fun i => act U (EuclideanSpace.single i 1), eE τ hτ, ?_, fun i => ?_⟩
  · have : w = act U (act Uᴴ w) := by rw [← act_mul, eU_mul, act_one]
    nth_rewrite 1 [this]
    ext j; rw [act_apply]
    have s : ∀ g : n → Vec n, (∑ i, g i) j = ∑ i, g i j := fun g => map_sum (AddMonoidHom.mk' (fun v : Vec n => v j) (fun _ _ => rfl)) g _
    rw [s]; refine Finset.sum_congr rfl fun i _ => ?_
    show _ = act Uᴴ w i * act U (EuclideanSpace.single i 1) j
    rw [sing, mul_comm]
  · have e : τ * U = U * diagonal (fun i => (eE τ hτ i : ℂ)) := by
      conv_lhs => rw [eU_spec τ hτ]
      rw [mul_assoc, eU_mul', mul_one]
    ext j; show act τ (act U (EuclideanSpace.single i 1)) j = (eE τ hτ i : ℂ) * act U (EuclideanSpace.single i 1) j
    rw [← act_mul, e, sing, sing, mul_diagonal, mul_comm]
omit hD in
lemma lft_sum (g : Spin L → Vec (Spin L)) : lft D (∑ i, g i) = ∑ i, lft D (g i) := by
  have : ∀ s : Finset (Spin L), lft D (∑ i ∈ s, g i) = ∑ i ∈ s, lft D (g i) := fun s => by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty, Finset.sum_empty, lft_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lft_add, ih]
  exact this _
omit hD in
lemma act_vsum {n ι : Type} [Fintype n] [DecidableEq n] [Fintype ι] (A : Matrix n n ℂ) (g : ι → Vec n) : act A (∑ i, g i) = ∑ i, act A (g i) := by unfold act; exact map_sum _ _ _
omit hD in
lemma Itw.fn {T : FOp L} {τ : SOp L} (h : Itw D T τ) (hT : Herm T) (hτ : Herm τ) (f : ℝ → ℂ) : Itw D (HI.fcal T f) (HI.fcal τ f) := by
  intro w
  obtain ⟨c, u, e, hw, hu⟩ := eig_exp hτ w
  have c' : ∀ i, act (HI.fcal T f) (lft D (u i)) = f (e i) • lft D (u i) := fun i => fcal_eigv hT f (by rw [h, hu, lft_smul])
  have c2 : ∀ i, act (HI.fcal τ f) (u i) = f (e i) • u i := fun i => fcal_eigv hτ f (hu i)
  rw [hw, lft_sum, act_vsum, act_vsum, lft_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [lft_smul, act_vsmul, act_vsmul, c', c2, lft_smul, lft_smul]
end W

section M
variable {D : Local} (hD : D.Good)
include hD
lemma dblE (C0 : ℝ) {𝒢 : Set (ℝ → ℝ)} (hf : 𝒢.Finite) (hs : ∀ g ∈ 𝒢, SmoothCpt g) (m : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℕ) (_ : NeZero L) (U U' : FOp L), (∃ i ≤ m, InN D C0 𝒢 i U) → (∃ i ≤ m, InN D C0 𝒢 i U') →
    opN (brk U (brk (Exch D.bF) U')) ≤ C / Nn L := by
  obtain ⟨C, c, hd⟩ := dblN hD C0 hf hs m
  refine ⟨C * 8, by positivity, fun L nz U U' hU hU' => ?_⟩
  have d := hd L nz U U' hU hU'
  have hN := Nn_pos (L := L)
  set κ := (Nn L)⁻¹ with hκ
  have k0 : 0 ≤ κ := kN
  have kn : κ * Nn L = 1 := inv_mul_cancel₀ hN.ne'
  have loc : ∀ l : Link L, Loc' l.set ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst : FOp L) := fun l y hy O hO => by
    simp only [Link.set, Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    have c1 : ∀ z, y ≠ z → (D.bF z : FOp L) * emb y O = emb y O * D.bF z := fun z h => by unfold Local.bF; exact emb_comm (Ne.symm h) _ _
    have c2 : ∀ z, y ≠ z → (D.bF z : FOp L)ᴴ * emb y O = emb y O * (D.bF z)ᴴ := fun z h => by unfold Local.bF; rw [emb_star]; exact emb_comm (Ne.symm h) _ _
    rw [add_mul, mul_add, mul_assoc, c1 _ hy.2, ← mul_assoc, c2 _ hy.1, mul_assoc, mul_assoc, c1 _ hy.1, ← mul_assoc _ᴴ, c2 _ hy.2, mul_assoc]
  have ho : ∀ l : Link L, opN ((D.bF l.fst : FOp L)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) ≤ 2 := fun l => by
    have m : ∀ x y : Site L, opN ((D.bF x : FOp L)ᴴ * D.bF y) ≤ 1 := fun x y => (opN_mul _ _).trans (mul_le_one₀ ((opN_star_le _).trans (bF_opN hD x)) (opN_nonneg _) (bF_opN hD y))
    have := m l.fst l.snd; have := m l.snd l.fst; exact (opN_add _ _).trans (by linarith)
  have each : ∀ l : Link L, opN (brk U (brk ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) U')) ≤ C * κ^2 * 8 := fun l => by
    refine (d l.set _ (loc l) (set_ne l)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hc : (l.set.card : ℝ) ≤ 2 := by exact_mod_cast set_card l
    have := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2) (ho l) (opN_nonneg _) (by norm_num); linarith
  have e : brk U (brk (Exch D.bF) U') = (-(1/2:ℂ)) • ∑ l : Link L, brk U (brk ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) U') := by
    have bz : ∀ (A : FOp L) (z : ℂ), brk (z • A) U' = z • brk A U' := fun A z => by unfold brk; rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    unfold Exch; rw [← neg_smul, bz, brk_smul', brk_suml, brk_sumr]
  have hc : ((Finset.univ : Finset (Link L)).card : ℝ) = 2 * Nn L := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, ZMod.card, Fintype.card_bool]; unfold Nn; push_cast; ring
  rw [e]; refine (opN_smul' _ _).trans ?_
  have hs := (opN_sum Finset.univ fun l : Link L => brk U (brk ((D.bF l.fst)ᴴ * D.bF l.snd + (D.bF l.snd)ᴴ * D.bF l.fst) U')).trans (Finset.sum_le_sum fun l _ => each l)
  rw [Finset.sum_const, nsmul_eq_mul, hc] at hs
  rw [norm_neg, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]
  calc _ ≤ 1/2 * (2 * Nn L * (C * κ^2 * 8)) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = C * κ * 8 * (κ * Nn L) := by ring
    _ = _ := by rw [kn, hκ, div_eq_mul_inv]; ring
set_option maxHeartbeats 1000000 in
/-- **Lemma H.18 without failures** (the constants do not depend on `D`-free data; any good `D` serves) -/
theorem H_18_pure_proof (m0 : ℝ) (hm : 0 < m0) (C1 : ℝ) : ∃ C cm : ℝ, 0 ≤ C ∧ H_18_pure m0 C1 C cm := by
  obtain ⟨C5, c5, h5⟩ := dblE hD 1 (𝒢 := {ff m0, ll m0}) (Set.toFinite _) (by rintro g (rfl | rfl); exacts [ff_s hm, ll_s hm]) 2
  refine ⟨(2 / m0 + 6) * C5, m0 / 300, by positivity, by positivity, fun L nz hev hL4 ψ E k0 h1 hE hc hex hP => ?_⟩
  have hN := Nn_pos (L := L)
  obtain ⟨i1, i2, i3⟩ := InF hD m0 (L := L)
  have iB := itw_B hD (L := L)
  have hK : (Exch D.bF : FOp L)ᴴ = Exch D.bF := by
    unfold Exch; rw [conjTranspose_neg, conjTranspose_smul, conjTranspose_sum]
    congr 2
    · norm_num
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
  have evl : ∀ (T : FOp L) (τ : SOp L), Itw D T τ → ∀ w, ev (lft D w) (Tᴴ * T) = ev w (τᴴ * τ) := fun T τ h w => by
    have a : ev (lft D w) (Tᴴ * T) = ((‖act T (lft D w)‖^2 : ℝ):ℂ) := by unfold ev; rw [act_mul, ← inner_act, conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; norm_cast
    have b : ev w (τᴴ * τ) = ((‖act τ w‖^2 : ℝ):ℂ) := by unfold ev; rw [act_mul, ← inner_act, conjTranspose_conjTranspose, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [a, b, h, lft_norm hD]
  have oB : ∀ s s' : Spin L, bp (bS L) 0 s s' ≠ 0 → (occ s' : ℤ) = occ s + 1 := fun s s' h => by
    unfold bp at h; rw [Matrix.smul_apply, Matrix.sum_apply] at h
    obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul h)
    rw [Matrix.smul_apply] at hx; exact_mod_cast bS_occ (right_ne_zero_of_mul hx)
  have an : ∀ {A : SOp L} {v : Vec (Spin L)} {s : Spin L}, act A v s ≠ 0 → ∃ s', A s s' ≠ 0 ∧ v s' ≠ 0 := fun h => by
    rw [act_apply] at h; obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact ⟨t, left_ne_zero_of_mul ht, right_ne_zero_of_mul ht⟩
  have hPs := P_he (bp (bS L) 0)
  have cP : CD (fun s : Spin L => (occ s : ℂ)) ((bp (bS L) 0)ᴴ * bp (bS L) 0) := CD.of_entry fun s s' h => by
    rw [mul_apply] at h; obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have h1 := left_ne_zero_of_mul hu; rw [conjTranspose_apply] at h1
    have a := oB _ _ (star_ne_zero.mp h1); have b := oB _ _ (right_ne_zero_of_mul hu)
    have : (occ s : ℤ) = occ s' := by omega
    exact_mod_cast this
  obtain ⟨ζ, hζ⟩ := polLad (pol hD (N1 hL4)) hm (K := (Exch D.bF : FOp L)) (ψ := lft D ψ) (E := E) (g := EX L) (k := C5 / Nn L)
    (by rw [lft_norm hD]; exact h1) (by rw [itw_K hD, hE, lft_smul]) hK (by rw [evl _ _ iB.1]; exact hP)
    (fun r v => ∃ w, v = lft D w ∧ ∀ s, w s ≠ 0 → (occ s : ℤ) = k0 + r) ⟨ψ, rfl, by simpa using hc⟩
    (fun r v f ⟨w, e, h⟩ => ⟨act (HI.fcal ((bp (bS L) 0)ᴴ * bp (bS L) 0) f) w, by rw [e]; exact (iB.2.mul iB.1).fn (P_he _) hPs f w, fun s hs => by
      obtain ⟨t, h1, h2⟩ := an hs
      have := (cP.fcal f).entry h1
      have : (occ s : ℤ) = occ t := by exact_mod_cast this
      rw [this]; exact h t h2⟩)
    (fun r v ⟨w, e, h⟩ => ⟨act (bp (bS L) 0) w, by rw [e]; exact iB.1 w, fun s hs => by obtain ⟨t, h1, h2⟩ := an hs; have := oB _ _ h1; have := h t h2; omega⟩)
    (fun r v ⟨w, e, h⟩ => ⟨act (bp (bS L) 0)ᴴ w, by rw [e]; exact iB.2 w, fun s hs => by
      obtain ⟨t, h1, h2⟩ := an hs; rw [conjTranspose_apply] at h1; have := oB _ _ (star_ne_zero.mp h1); have := h t h2; omega⟩)
    (fun r v z ⟨w, e, h⟩ => ⟨z • w, by rw [e, lft_smul], fun s hs => h s (right_ne_zero_of_mul (by simpa using hs))⟩)
    (ι := Empty) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim)
    (fun r v hv ⟨w, e, _⟩ => by rw [e, lft_Exch hD]; exact gs_le _ _ (by rw [← lft_norm hD, ← e]; exact hv))
    (fun r v hv _ _ => by
      have b := fun A : FOp L => ex_norm_le (vst_state hv) A
      simp only [ex_vstv] at b
      exact ⟨(b _).trans (h5 L nz _ _ i1 i1), (b _).trans (h5 L nz _ _ i3 i2)⟩)
  have ch : ∀ r : ℤ, ∃ w : Vec (Spin L), |(r:ℝ)| ≤ m0 / 300 * Nn L → ζ r = lft D w ∧ ∀ s, w s ≠ 0 → (occ s : ℤ) = k0 + r := fun r => by
    by_cases h : |(r:ℝ)| ≤ m0 / 300 * Nn L
    · obtain ⟨-, ⟨w, a, b⟩, -⟩ := hζ r (by rw [div_inv_eq_mul]; exact h); exact ⟨w, fun _ => ⟨a, b⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using ch
  refine ⟨w, fun r hr => ?_⟩
  obtain ⟨z1, -, z3⟩ := hζ r (by rw [div_inv_eq_mul]; exact hr)
  obtain ⟨a, b⟩ := hw r hr
  rw [a] at z1 z3
  rw [lft_norm hD] at z1; rw [lft_Exch hD] at z3
  refine ⟨z1, b, z3.trans (le_of_eq ?_)⟩
  field_simp
end M
#print axioms H_18_pure_proof
end FH.HX

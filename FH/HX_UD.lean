/-
FH.HX_UD: Lemma A.4 / (A8) with tilts for the symmetric part: the second difference in the tilt of the rotated Hamiltonian `gH` of FH.P_Geo is
`(a ε)⁻¹ ∑_e Q_e (ΔW_e) Q_e` plus a matrix of norm at most `C β² N` (`gH_d2`), where `β` bounds the tilts of the edges. This is what Remark (c) after Lemma A.5 is used for in Lemma G.12.
-/
import FH.HX_UC

open Matrix Filter Topology
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX.U
open FH.HI FH.HR FH.HX FH.HX.Pm FH.P

/-! ## scalars -/
lemma co_exp {t β : ℝ} (h : |t| ≤ β) (hβ : β ≤ 1) : |Real.exp t| ≤ 3 ∧ |Real.exp t - 1| ≤ 2 * β * 3 ∧ |Real.exp t + Real.exp (-t) - 1 - 1| ≤ (2*β)^2 * 3 := by
  have h1 : |t| ≤ 1 := h.trans hβ
  have t0 := abs_nonneg t
  have a := Real.abs_exp_sub_one_sub_id_le h1
  have b := Real.abs_exp_sub_one_sub_id_le (x := -t) (by rwa [abs_neg])
  have c := Real.abs_exp_sub_one_le h1
  have s : t^2 ≤ β^2 := by rw [← sq_abs]; exact pow_le_pow_left₀ t0 h 2
  rw [neg_sq] at b
  refine ⟨?_, by linarith, ?_⟩
  · rw [abs_of_pos (Real.exp_pos _)]; have := (abs_le.mp c).2; linarith
  · rw [abs_le] at a b ⊢; constructor <;> nlinarith
section
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ}
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
lemma T3.coef {n : Type} [Fintype n] [DecidableEq n] {c1 c2 c0 k δ : ℝ} (h1 : |c1| ≤ k) (h2 : |c2| ≤ k) (h0 : |c0| ≤ k) (h3 : |c1 - c0| ≤ δ * k) (h4 : |c2 - c0| ≤ δ * k) (h5 : |c1 + c2 - c0 - c0| ≤ δ^2 * k)
    {A : Matrix n n ℂ} (hA : opN A ≤ 1) : T3 k δ ((c1:ℂ) • A) ((c2:ℂ) • A) ((c0:ℂ) • A) := by
  have g : ∀ {c m : ℝ}, |c| ≤ m → opN ((c:ℂ) • A) ≤ m := fun {c m} h => (opN_smul' _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact (mul_le_of_le_one_right (abs_nonneg _) hA).trans h)
  refine ⟨g h1, g h2, g h0, ?_, ?_, ?_⟩
  · rw [← sub_smul]; exact_mod_cast g h3
  · rw [← sub_smul]; exact_mod_cast g h4
  · rw [← add_smul, ← sub_smul, ← sub_smul]; exact_mod_cast g h5
lemma tl_co (σ : Bool) {t β : ℝ} (h : |t| ≤ β) (hβ : β ≤ 1) {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (hA : opN A ≤ 1) :
    T3 3 (2*β) ((FH.P.tl σ t : ℂ) • A) ((FH.P.tl σ (-t) : ℂ) • A) ((FH.P.tl σ 0 : ℂ) • A) := by
  have b0 : 0 ≤ β := (abs_nonneg _).trans h
  cases σ
  · unfold FH.P.tl; simp only [Bool.false_eq_true, if_false]
    exact T3.coef (by norm_num) (by norm_num) (by norm_num) (by simp; positivity) (by simp; positivity) (by simp; positivity) hA
  · unfold FH.P.tl; simp only [if_true, Real.exp_zero]
    have a := co_exp h hβ; have b := co_exp (t := -t) (by rwa [abs_neg]) hβ
    exact T3.coef a.1 b.1 (by norm_num) a.2.1 b.2.1 a.2.2 hA
/-- norm of a tilted letter -/
def aT (r : ℝ) : ℝ := ∑ i : ZMod 4, ∑ j : ZMod 4, ∑ _σ : Bool, ‖(Tm r i j : ℂ)‖ * (3 + 3)
lemma aT_nn (r : ℝ) : 0 ≤ aT r := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
lemma WT3 (ho : Function.Injective o) (r : ℝ) (x y : S) {t β : ℝ} (h : |t| ≤ β) (hβ : β ≤ 1) : T3 (aT r) (2*β) (WT o r x y t) (WT o r x y (-t)) (WT o r x y 0) := by
  unfold WT aT
  refine T3.neg (T3.sum _ fun i _ => T3.sum _ fun j _ => T3.sum _ fun σ _ => T3.smul (T3.add ?_ ?_) _)
  · have := tl_co σ (t := -t) (by rwa [abs_neg]) hβ (hop_le ho x y (i,σ) (j,σ)); rwa [show (-(0:ℝ)) = 0 by simp]
  · have := tl_co σ h hβ (A := ((cOp o x (i,σ))ᴴ * cOp o y (j,σ))ᴴ) ((opN_star_le _).trans (hop_le ho x y (i,σ) (j,σ))); exact this
lemma WT_gr (r : ℝ) (x y z : S) (t : ℝ) : FH.AR.Gr (Zz z) (sz x z * sz y z) (WT o r x y t) := by
  unfold WT
  refine FH.AR.Gr.neg (FH.AR.Gr.sum _ fun i _ => FH.AR.Gr.sum _ fun j _ => FH.AR.Gr.sum _ fun σ _ => FH.AR.Gr.smul _ (FH.AR.Gr.add (FH.AR.Gr.smul _ (hop_gr _ _ _ _ _)) (FH.AR.Gr.smul _ ?_)))
  exact gr_star (Zz_star z) (ss _ _ _) (ssr _ _ _) (hop_gr _ _ _ _ _)
end

section L
variable {D : Local} (hD : D.Good) {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ} (ho : Function.Injective o) {I : Type} [Fintype I] [DecidableEq I] {fs sn : I → S} (hG : Gr4 fs sn) {θ : I → ℝ} {β : ℝ} (hθ : ∀ e, |θ e| ≤ β) (hβ : β ≤ 1)
local notation "MM" => Matrix (S → Loc) (S → Loc) ℂ
/-- no tilt -/
abbrev zz : I → ℝ := fun _ => 0
lemma gW_al (θ : I → ℝ) (e : I) : Al o (gs2 fs sn e) false (gW D o fs sn θ e) := by
  have h1 : fs e ∈ gs2 fs sn e := by simp [gs2]
  have h2 : sn e ∈ gs2 fs sn e := by simp [gs2]
  unfold gW WT; exact .neg (.sum _ fun i _ => .sum _ fun j _ => .sum _ fun σ _ => .smul _ (.add (.smul _ (.hop h1 h2 _ _)) (.smul _ (.star (.hop h1 h2 _ _)))))
include hD
lemma gS1e_al (θ : I → ℝ) (e : I) : Al o (gs2 fs sn e) false (gS1e D o fs sn θ e) := .SX hD (gW_al θ e)
lemma gB_al (θ : I → ℝ) (e : I) : Al o (gs2 fs sn e) false (gB D o fs sn θ e) := .sub (gW_al θ e) (.smul _ (.offX hD (gW_al θ e)))
omit hD in
/-- the letters of `S₂` -/
def s2T (D : Local) (o : S → ℕ) (fs sn : I → S) (θ : I → ℝ) (p : I × I) : MM := if (gs2 fs sn p.1 ∩ gs2 fs sn p.2).Nonempty then D.SX o (gs2 fs sn p.1 ∪ gs2 fs sn p.2) (gA2 D o fs sn θ p.1 p.2) else 0
lemma s2T_al (θ : I → ℝ) (p : I × I) : Al o (gs2 fs sn p.1 ∪ gs2 fs sn p.2) false (s2T D o fs sn θ p) := by
  unfold s2T; split_ifs
  · have a := (gS1e_al hD (o := o) θ p.1).mono (Finset.subset_union_left (s₁ := gs2 fs sn p.1) (s₂ := gs2 fs sn p.2))
    have b := (gB_al hD (o := o) θ p.2).mono (Finset.subset_union_right (s₁ := gs2 fs sn p.1) (s₂ := gs2 fs sn p.2))
    exact .SX hD (.sub (.mul' a b) (.mul' b a))
  · exact .zero
omit hD in
lemma gS2_sum (θ : I → ℝ) : gS2 D o fs sn θ = ∑ p : I × I, s2T D o fs sn θ p := by rw [Fintype.sum_prod_type]; rfl
/-- `S_X`, `off_X` as linear maps -/
def SXl (D : Local) (o : S → ℕ) (X : Finset S) : MM →ₗ[ℂ] MM := (LinearMap.mulRight ℂ (D.PX X)).comp (LinearMap.mulLeft ℂ (D.RX o X)) - (LinearMap.mulRight ℂ (D.RX o X)).comp (LinearMap.mulLeft ℂ (D.PX X))
omit hD in
lemma SXl_ap (X : Finset S) (A : MM) : SXl D o X A = D.SX o X A := rfl
def ofl (D : Local) (X : Finset S) : MM →ₗ[ℂ] MM := (LinearMap.mulRight ℂ (D.QX X)).comp (LinearMap.mulLeft ℂ (D.PX X)) + (LinearMap.mulRight ℂ (D.PX X)).comp (LinearMap.mulLeft ℂ (D.QX X))
omit hD in
lemma ofl_ap (X : Finset S) (A : MM) : ofl D X A = D.offX X A := rfl
include ho hθ hβ
omit hD in
lemma gW3 (e : I) : T3 (aT D.r) (2*β) (gW D o fs sn θ e) (gW D o fs sn (-θ) e) (gW D o fs sn zz e) := WT3 ho _ _ _ (hθ e) hβ
lemma gS1e3 (e : I) : T3 (112 * aT D.r) (2*β) (gS1e D o fs sn θ e) (gS1e D o fs sn (-θ) e) (gS1e D o fs sn zz e) :=
  (gW3 ho hθ hβ e).map (F := SXl D o (gs2 fs sn e)) (fun X => SX_le hD _ X) (by norm_num)
lemma gB3 (e : I) : T3 (2 * aT D.r) (2*β) (gB D o fs sn θ e) (gB D o fs sn (-θ) e) (gB D o fs sn zz e) := by
  have b0 : 0 ≤ β := (abs_nonneg _).trans (hθ e)
  have w := gW3 (D := D) ho hθ hβ (fs := fs) (sn := sn) e
  have a := w.add ((w.map (K := 2) (F := ofl D (gs2 fs sn e)) (fun X => offX_le hD _ X) (by norm_num)).smul (-(1/2:ℂ)))
  unfold gB; simp only [ofl_ap, neg_smul, ← sub_eq_add_neg] at a
  exact a.mono (by positivity) (by rw [norm_neg, show ‖(1/2:ℂ)‖ = 1/2 by norm_num]; linarith) le_rfl
/-- norm of the letters of `S₂` -/
def aS (D : Local) : ℝ := 112 * (448 * aT D.r ^ 2)
omit hD ho hθ hβ in
lemma aS_nn (D : Local) : 0 ≤ aS D := by unfold aS; positivity
lemma s2T3 (p : I × I) : T3 (aS D) (4*β) (s2T D o fs sn θ p) (s2T D o fs sn (-θ) p) (s2T D o fs sn zz p) := by
  have b0 : 0 ≤ β := (abs_nonneg _).trans (hθ p.1)
  have an := aT_nn D.r
  unfold s2T; split_ifs
  · have a := gS1e3 hD ho hθ hβ (fs := fs) (sn := sn) p.1; have b := gB3 hD ho hθ hβ (fs := fs) (sn := sn) p.2
    have c := (a.mul b (by positivity)).add ((b.mul a (by positivity)).neg)
    simp only [← sub_eq_add_neg] at c
    exact ((c.mono (a' := 448 * aT D.r ^ 2) (δ' := 4*β) (by positivity) (le_of_eq (by ring)) (by linarith)).map (F := SXl D o (gs2 fs sn p.1 ∪ gs2 fs sn p.2)) (fun X => SX_le hD _ X) (by norm_num))
  · exact T3.const _ (by rw [opN_zero']; exact aS_nn D) (by positivity)
include hG
lemma lt1 : Lt o (gS1e D o fs sn θ) (gS1e D o fs sn (-θ)) (gS1e D o fs sn zz) (gs2 fs sn) 2 4 (112 * aT D.r) (2*β) where
  a1 := gS1e_al hD θ
  a2 := gS1e_al hD (-θ)
  a0 := gS1e_al hD zz
  k1 := by norm_num
  card := g2c
  cnt := fun Y => ⟨Edg fs sn Y, (Edg_c hG Y).trans_eq (mul_comm _ _), fun i hi => Or.inr (Edg_dj hi)⟩
  t := gS1e3 hD ho hθ hβ
lemma lt2 : Lt o (s2T D o fs sn θ) (s2T D o fs sn (-θ)) (s2T D o fs sn zz) (fun p : I × I => gs2 fs sn p.1 ∪ gs2 fs sn p.2) 4 64 (aS D) (4*β) where
  a1 := s2T_al hD θ
  a2 := s2T_al hD (-θ)
  a0 := s2T_al hD zz
  k1 := by norm_num
  card := fun p => (Finset.card_union_le _ _).trans (by have := g2c (fs := fs) (sn := sn) p.1; have := g2c (fs := fs) (sn := sn) p.2; omega)
  cnt := fun Y => by
    refine ⟨Prs fs sn (Edg fs sn Y), ?_, fun p hp => ?_⟩
    · have a := Prs_c hG (Edg fs sn Y); have b := Edg_c hG Y; omega
    · by_cases h : p.1 ∈ Edg fs sn Y ∨ p.2 ∈ Edg fs sn Y
      · left
        have k : ¬ (gs2 fs sn p.1 ∩ gs2 fs sn p.2).Nonempty := by
          rintro ⟨y, hy⟩; rw [Finset.mem_inter] at hy; apply hp; unfold Prs; rw [Finset.mem_biUnion]
          rcases h with h | h
          · exact ⟨_, h, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨p.2, Finset.mem_biUnion.mpr ⟨y, hy.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩⟩, rfl⟩)⟩
          · exact ⟨_, h, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p.1, Finset.mem_biUnion.mpr ⟨y, hy.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.1⟩⟩, rfl⟩)⟩
        unfold s2T; simp only [if_neg k, and_self]
      · right; rw [not_or] at h; exact Finset.disjoint_union_left.mpr ⟨Edg_dj h.1, Edg_dj h.2⟩
  t := s2T3 hD ho hθ hβ
omit hG hθ hβ
/-- `[S₁, ∑ h_x] = - ∑ off W_e` -/
lemma brS1 (θ : I → ℝ) : brk (gS1 D o fs sn θ) (∑ x, D.hx o x) = -∑ e, D.offX (gs2 fs sn e) (gW D o fs sn θ e) := by
  unfold gS1; rw [brk_sm, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun e _ => ?_
  have h := RX_alg hD (o := o) (gs2 fs sn e)
  have q : ∑ x, D.hx o x = kX D o (gs2 fs sn e) + ∑ x ∈ Finset.univ \ gs2 fs sn e, D.hx o x := by
    unfold kX; rw [add_comm]; exact (Finset.sum_sdiff (Finset.subset_univ _)).symm
  have c : gS1e D o fs sn θ e * (∑ x ∈ Finset.univ \ gs2 fs sn e, D.hx o x) = (∑ x ∈ Finset.univ \ gs2 fs sn e, D.hx o x) * gS1e D o fs sn θ e := by
    rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun x hx => ?_
    exact (gS1e_al hD θ e).comm ho (Finset.disjoint_singleton_right.mpr (Finset.mem_sdiff.mp hx).2) (Al.hx x (Finset.mem_singleton_self x))
  rw [q]; exact FH.A.A_3_comm (kX_P hD _) (P_kX hD _) h.1 h.2.1 c
omit ho in
/-- `W_e - off W_e = Q_e W_e Q_e` -/
lemma W_off (hne : ∀ e, fs e ≠ sn e) (θ : I → ℝ) (e : I) : gW D o fs sn θ e - D.offX (gs2 fs sn e) (gW D o fs sn θ e) = D.QX (gs2 fs sn e) * gW D o fs sn θ e * D.QX (gs2 fs sn e) := by
  have g := WT_gr (o := o) D.r (fs e) (sn e) (fs e) (θ e)
  rw [show sz (fs e) (fs e) * sz (sn e) (fs e) = -1 by unfold sz; rw [if_pos rfl, if_neg (hne e).symm]; ring] at g
  have m : fs e ∈ gs2 fs sn e := by simp [gs2]
  have z : D.PX (gs2 fs sn e) * gW D o fs sn θ e * D.PX (gs2 fs sn e) = 0 := FH.AR.Gr.vanish g (PX_Z hD m).1 (PX_Z hD m).2
  set W := gW D o fs sn θ e; set P : MM := D.PX (gs2 fs sn e)
  unfold Local.offX Local.QX
  calc _ = P * W * P + (1 - P) * W * (1 - P) := by noncomm_ring
    _ = _ := by rw [z, zero_add]
end L
end FH.HX.U
#print axioms FH.HX.U.W_off
#print axioms FH.HX.U.brS1

/-
FH.HR_Refute (second encoding of Parts H, I): `EvenOn` of FH.I_Model is too weak, and `H_4` as encoded in FH.H_Stmt is false.
The text is not affected: an even operator supported in `X` commutes with `c_{y,m}` AND with `c†_{y,m}`, `y ∉ X`.
* `evenOn_pair`: `A = c_{0,k}c_{0,l}` is `EvenOn ∅`, although it is supported at the site `0`.
* `H_4_false`: hence `¬ H_4 D` for good local data (X = ∅, one factor `N⁻¹∑ n_x`).
* `EvenOn'`, `I_1'`, `H_4'`: corrected versions.  `I_1'` also asks that `a_x`, `D_X`, `V_X` are Hermitian (line 1849)
  and that the letters `V_X` have `X ≠ ∅` (otherwise a scalar of any size could hide there).
-/
import FH.HR_Rho
import FH.H_Stmt

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

/-- even operator supported in `X` (corrected) -/
def EvenOn' {L : ℕ} [NeZero L] (X : Finset (Site L)) (A : FOp L) : Prop :=
  EvenOn X A ∧ ∀ y ∉ X, ∀ m, A * (cOp (oT L) y m)ᴴ = (cOp (oT L) y m)ᴴ * A
/-- Lemma I.1 (line 1847), corrected: Hermitian terms and the right support condition -/
def I_1' (D : Local) (C ε1 : ℝ) : Prop :=
  ∀ ε, 0 < ε → ε < ε1 → ∀ L : ℕ, ∀ _ : NeZero L, Even L → 4 ≤ L → ∀ μ : ℝ,
    ∃ (cL : ℝ) (a : Site L → FOp L) (nD nV : ℕ) (X : Fin nD → Finset (Site L)) (DX : Fin nD → FOp L)
      (X' : Fin nV → Finset (Site L)) (VX : Fin nV → FOp L),
      Hmu D L ε μ = (cL:ℂ) • 1 + ∑ x, a x + Exch D.bF - (μ:ℂ) • Qop L + ∑ i, DX i + ∑ i, VX i ∧
      (∀ x, Herm (a x) ∧ EvenOn' {x} (a x) ∧ a x * Qop L = Qop L * a x ∧ a x = D.qF x * a x * D.qF x ∧
        ∀ v, D.g / ε^2 * (ev v (D.qF x)).re ≤ (ev v (a x)).re) ∧
      (∀ i, Herm (DX i) ∧ EvenOn' (X i) (DX i) ∧ DX i * Qop L = Qop L * DX i ∧ DX i = D.QX (X i) * DX i * D.QX (X i)) ∧
      (∀ i, Herm (VX i) ∧ EvenOn' (X' i) (VX i) ∧ VX i * Qop L = Qop L * VX i ∧ (X' i).Nonempty) ∧
      (∀ x, ∑ i, (if x ∈ X i then ((X i).card:ℝ)^2 * opN (DX i) else 0) ≤ C / ε) ∧
      ∀ x, ∑ i, (if x ∈ X' i then ((X' i).card:ℝ)^2 * opN (VX i) else 0) ≤ C * ε
theorem I_1_of' {D : Local} {C ε1 : ℝ} (h : I_1' D C ε1) : I_1 D C ε1 := by
  intro ε h0 h1 L nz he h4 μ
  obtain ⟨cL, a, nD, nV, X, DX, X', VX, e, p1, p2, p3, p4, p5⟩ := h ε h0 h1 L nz he h4 μ
  exact ⟨cL, a, nD, nV, X, DX, X', VX, e, fun x => ⟨(p1 x).2.1.1, (p1 x).2.2⟩, fun i => ⟨(p2 i).2.1.1, (p2 i).2.2⟩, fun i => ⟨(p3 i).2.1.1, (p3 i).2.2.1⟩, p4, p5⟩

/-- Lemma H.4 (line 2236), corrected (`EvenOn'`), the rest as in FH.H_Stmt -/
def H_4' (D : Local) : Prop :=
  ∀ (C0 : ℝ) (𝒢 : Set (ℝ → ℝ)) (m : ℕ), 𝒢.Finite → (∀ g ∈ 𝒢, SmoothCpt g) →
    (∀ k : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (X : Finset (Site L)) (A : FOp L), EvenOn' X A →
      ∀ Us : List (FOp L), Us.length = k → (∀ U ∈ Us, ∃ i ≤ m, InN D C0 𝒢 i U) →
        opN (iter Us A) ≤ C * (X.card:ℝ)^k * opN A * (Nn L)^(-(k:ℤ)) ∧
        (A = D.QX X * A * D.QX X → iter Us A = D.QX X * iter Us A * D.QX X)) ∧
    (∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ U U' : FOp L, (∃ i ≤ m, InN D C0 𝒢 i U) → (∃ i ≤ m, InN D C0 𝒢 i U') →
        opN (brk U U') ≤ C / Nn L) ∧
    (∀ (φ φ' : ℝ → ℝ) (c0 : ℝ), SmoothCpt φ → SmoothCpt φ' → 0 < c0 →
      (∀ s ∈ Function.support φ, ∀ t ∈ Function.support φ', c0 ≤ |s - t|) →
      ∀ K : ℕ, ∃ C : ℝ, ∀ L : ℕ, ∀ _ : NeZero L, Even L → ∀ (X : Finset (Site L)) (A U U' : FOp L), EvenOn' X A →
        (∃ i ≤ m, InN D C0 𝒢 i U) → (∃ i ≤ m, InN D C0 𝒢 i U') → X.Nonempty →
        opN (fcal (Pop D.bF) (fun t => (φ t:ℂ)) * (U * A * U') * fcal (Pop D.bF) (fun t => (φ' t:ℂ)))
          ≤ C * (X.card:ℝ)^K * opN A * (Nn L)^(-(K:ℤ)))

section Pair
variable {L : ℕ} [NeZero L] {x : Site L} {k l : LMode} (hkl : k ≠ l)
lemma cOp_num {s s' : Fock L} (h : cOp (oT L) x k s s' ≠ 0) : cnt nocc s' = cnt nocc s + 1 := by
  rw [cOp_entry] at h
  have h1 : s' x k = true ∧ s = rem s' x k := by by_contra hc; exact h (if_neg hc)
  obtain ⟨h1, rfl⟩ := h1
  have a := cnt_rem nocc s' x k
  have b := nup_upd (s' x) k.1 k.2 h1; have c := ndn_upd (s' x) k.1 k.2 h1
  have e1 := nocc_split (s' x); have e2 := nocc_split (Function.update (s' x) k false)
  rw [show (k.1, k.2) = k from rfl] at b c
  cases hb : k.2 <;> simp [hb] at b c <;> omega
lemma pair_num {s s' : Fock L} (h : (cOp (oT L) x k * cOp (oT L) x l) s s' ≠ 0) : cnt nocc s' = cnt nocc s + 2 := by
  rw [mul_apply] at h
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have a := cOp_num (left_ne_zero_of_mul ht); have b := cOp_num (right_ne_zero_of_mul ht)
  omega
include hkl
lemma pair_ne : (cOp (oT L) x k * cOp (oT L) x l : FOp L) ≠ 0 := by
  intro h
  have hne : ((x, k) : Site L × LMode) ≠ (x, l) := fun e => hkl (Prod.ext_iff.mp e).2
  have z : ∀ m n : LMode, (cOp (oT L) x m : FOp L) * cOp (oT L) x n = 0 → m ≠ n → (cOp (oT L) x m : FOp L) = 0 := by
    intro m n h0 hmn
    have h1 := c_cd_same (o := oT L) (oT_inj L) x n
    have h2 := c_cd (o := oT L) (oT_inj L) (x := x) (y := x) (m := m) (k := n) (fun e => hmn (Prod.ext_iff.mp e).2)
    calc (cOp (oT L) x m : FOp L) = cOp (oT L) x m * (cOp (oT L) x n * (cOp (oT L) x n)ᴴ + (cOp (oT L) x n)ᴴ * cOp (oT L) x n) := by rw [h1, mul_one]
      _ = (cOp (oT L) x m * cOp (oT L) x n) * (cOp (oT L) x n)ᴴ + (cOp (oT L) x m * (cOp (oT L) x n)ᴴ) * cOp (oT L) x n := by
        rw [mul_add, mul_assoc, mul_assoc]
      _ = 0 := by rw [h0, h2, neg_mul, mul_assoc, h0]; simp
  have hk := z k l h hkl
  have h1 := c_cd_same (o := oT L) (oT_inj L) x k
  rw [hk] at h1; simp at h1
lemma evenOn_pair : EvenOn (∅ : Finset (Site L)) (cOp (oT L) x k * cOp (oT L) x l) := by
  constructor
  · refine CD.of_entry (f := fun s => sgn (cnt nocc s)) fun s s' h => ?_
    show sgn _ = sgn _
    rw [pair_num h]; unfold sgn; rw [pow_add]; norm_num
  · intro y _ m
    have anti : ∀ n : LMode, (cOp (oT L) x n : FOp L) * cOp (oT L) y m = -(cOp (oT L) y m * cOp (oT L) x n) := by
      intro n
      by_cases e : ((x, n) : Site L × LMode) = (y, m)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp e
        have := c_sq (o := oT L) (oT_inj L) x n
        show (cOp (oT L) x n : FOp L) * cOp (oT L) x n = -(cOp (oT L) x n * cOp (oT L) x n)
        rw [this, neg_zero]
      · exact c_c (o := oT L) (oT_inj L) e
    rw [mul_assoc, anti l, mul_neg, ← mul_assoc, anti k, neg_mul, neg_neg, mul_assoc]
/-- the pair does not commute with the total charge -/
lemma pair_Q : (cOp (oT L) x k * cOp (oT L) x l) * Qop L ≠ Qop L * (cOp (oT L) x k * cOp (oT L) x l) := by
  intro h
  apply pair_ne (x := x) hkl
  ext s s'
  by_contra hne
  have a := CD.entry (f := fun s => (qtot L s : ℂ)) h hne
  have a' : qtot L s = qtot L s' := Complex.ofReal_injective a
  have b := pair_num hne
  have c : ∀ t : Fock L, cnt nocc t = cnt nup t + cnt ndn t := fun t => by
    unfold cnt; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun x _ => nocc_split _
  rw [c, c] at b
  have b' : (cnt nup s' : ℝ) + cnt ndn s' = cnt nup s + cnt ndn s + 2 := by exact_mod_cast b
  unfold qtot at a'; linarith
end Pair

lemma sm_brk {n : Type*} [Fintype n] [DecidableEq n] (c : ℂ) (Q A : Matrix n n ℂ) : c • (Q * A - A * Q) = (c • Q) * A - A * (c • Q) := by
  rw [smul_sub, smul_mul_assoc, mul_smul_comm]
lemma opN_zero {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} (h : opN A ≤ 0) : A = 0 := by
  refine mat_ext fun v => ?_
  have := norm_act_le A v
  have h2 : ‖act A v‖ ≤ 0 := this.trans (mul_nonpos_of_nonpos_of_nonneg h (norm_nonneg _))
  rw [norm_le_zero_iff.mp h2]; ext i; simp [act_apply]
/-- **`H_4` as encoded in FH.H_Stmt is false** for every `D` with `D.Good` -/
theorem H_4_false {D : Local} (hD : D.Good) : ¬ H_4 D := by
  intro h
  let C0 : ℝ := ∑ x : Site 2, opN (nF x : FOp 2)
  obtain ⟨h1, -, -⟩ := h C0 ∅ 1 Set.finite_empty (fun g hg => hg.elim)
  obtain ⟨C, hC⟩ := h1 1
  let U : FOp 2 := ((Nn 2)⁻¹ : ℂ) • Qop 2
  have hU : InN D C0 ∅ 1 U := by
    have hs : NormSum D C0 U := by
      refine ⟨fun _ => 1, fun x => nF x, fun x => by simp, fun x => ⟨Algebra.subset_adjoin (by simp), ?_, ?_⟩, ?_⟩
      · refine (CD.of_entry (f := fun s : Fock 2 => (((nup (s x) : ℝ) + ndn (s x)) / 2 - 1 : ℝ) |> (fun t : ℝ => (t:ℂ))) (A := D.qF x) fun s s' hne => ?_).symm
        have hp : EvL (1 : Matrix Loc Loc ℂ) := fun a b hab => by
          rw [show a = b by by_contra hc; exact hab (one_apply_ne hc)]
        have e : (D.qF x : FOp 2) s s' = (if s = s' then 1 else 0) - (D.pS x : FOp 2) s s' := by
          unfold Local.qF; rw [Matrix.sub_apply, one_apply]
        by_cases hss : s = s'
        · rw [hss]
        · rw [e, if_neg hss, zero_sub, neg_ne_zero] at hne
          unfold Local.pS at hne; rw [emb_entry] at hne
          have hy : ∀ y, y ≠ x → s y = s' y := by by_contra hc; exact hne (if_neg hc)
          rw [if_pos hy, Matrix.add_apply] at hne
          have key : nup (s x) = nup (s' x) ∧ ndn (s x) = ndn (s' x) := by
            by_cases h2 : kb D.v2 D.v2 (s x) (s' x) = 0
            · rw [h2, zero_add] at hne; unfold kb at hne
              have a := hD.four (s x) (fun e => hne (by rw [e]; simp)); have b := hD.four (s' x) (fun e => hne (by rw [e]; simp))
              exact ⟨by rw [a.1, b.1], by rw [a.2, b.2]⟩
            · unfold kb at h2
              have a := hD.two (s x) (fun e => h2 (by rw [e]; simp)); have b := hD.two (s' x) (fun e => h2 (by rw [e]; simp))
              exact ⟨by rw [a.1, b.1], by rw [a.2, b.2]⟩
          simp only [key.1, key.2]
      · exact Finset.single_le_sum (f := fun x : Site 2 => opN (nF x : FOp 2)) (fun _ _ => opN_nonneg _) (Finset.mem_univ x)
      · simp only [one_smul]; rw [← Qop_sum]
    have := InN.sum (InN.one (D := D) (L := 2) (C0 := C0) (𝒢 := ∅)) hs
    rwa [mul_one] at this
  have hkl : ((0, false) : LMode) ≠ (1, false) := by decide
  have hE := evenOn_pair (L := 2) (x := 0) hkl
  have b := (hC 2 inferInstance even_two ∅ _ hE [U] rfl (fun V hV => ⟨1, le_rfl, by rw [List.mem_singleton.mp hV]; exact hU⟩)).1
  have b0 : opN (iter [U] (cOp (oT 2) (0 : Site 2) (0, false) * cOp (oT 2) 0 (1, false))) ≤ 0 := by
    refine b.trans (le_of_eq ?_)
    rw [Finset.card_empty, Nat.cast_zero, pow_one, mul_zero, zero_mul, zero_mul]
  have z := opN_zero b0
  apply pair_Q (L := 2) (x := 0) hkl
  have hN : ((Nn 2)⁻¹ : ℂ) ≠ 0 := by unfold Nn; norm_num
  have z' : ((Nn 2)⁻¹ : ℂ) • (Qop 2 * (cOp (oT 2) (0 : Site 2) (0, false) * cOp (oT 2) 0 (1, false)) - (cOp (oT 2) (0 : Site 2) (0, false) * cOp (oT 2) 0 (1, false)) * Qop 2) = 0 := by
    exact (sm_brk _ _ _).trans z
  rcases smul_eq_zero.mp z' with h | h
  · exact absurd h hN
  · exact (sub_eq_zero.mp h).symm
/-- the corrected notion excludes the pair -/
theorem not_evenOn'_pair {L : ℕ} [NeZero L] {x : Site L} {k l : LMode} (hkl : k ≠ l) :
    ¬ EvenOn' (∅ : Finset (Site L)) (cOp (oT L) x k * cOp (oT L) x l) := by
  rintro ⟨-, h⟩
  have hs := c_sq (o := oT L) (oT_inj L) x l
  have h1 := h x (Finset.notMem_empty _) l
  have h2 := c_cd_same (o := oT L) (oT_inj L) x l
  have h3 := c_cd (o := oT L) (oT_inj L) (x := x) (y := x) (m := k) (k := l) (fun e => hkl (Prod.ext_iff.mp e).2)
  -- `c_k c_l c_l† = c_l† c_k c_l = - c_k c_l† c_l`, so `c_k = 0`
  have e : (cOp (oT L) x k : FOp L) = 0 := by
    calc (cOp (oT L) x k : FOp L) = cOp (oT L) x k * (cOp (oT L) x l * (cOp (oT L) x l)ᴴ + (cOp (oT L) x l)ᴴ * cOp (oT L) x l) := by rw [h2, mul_one]
      _ = (cOp (oT L) x k * cOp (oT L) x l) * (cOp (oT L) x l)ᴴ + (cOp (oT L) x k * (cOp (oT L) x l)ᴴ) * cOp (oT L) x l := by
        rw [mul_add, mul_assoc, mul_assoc]
      _ = 0 := by rw [h1, h3, neg_mul, mul_assoc]; exact add_neg_cancel _
  exact pair_ne (x := x) hkl (by rw [e, zero_mul])
#print axioms H_4_false
#print axioms not_evenOn'_pair
end FH.HR

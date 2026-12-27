/-
FH.HR_Fill (second encoding of Parts H, I): Lemma I.2 (line 1857) proved for good local data: `I_2_proof`.
`fill_dual`: `ω^fill(∏ O_x) = ω(∏ φ(O_x))`, `φ(O) = ⟨2|O|2⟩ q + Ô`; positivity from an explicit Kraus form.
-/
import FH.HR_I5

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

section F
variable {D : Local} {L : ℕ} [NeZero L]
/-- `v_a` -/
def vv (D : Local) (a : Bool) : Loc → ℝ := if a then D.v4 else D.v2
/-- `1 - p` on one plaquette -/
def qloc (D : Local) : Matrix Loc Loc ℂ := 1 - (kb D.v2 D.v2 + kb D.v4 D.v4)
/-- one-site factor of `fill` -/
def Mf (D : Local) (a b : Bool) : Matrix Loc Loc ℂ := (if a = false ∧ b = false then qloc D else 0) + kb (vv D b) (vv D a)
lemma ex_prodEmb (ω : FOp L) (A : Site L → Matrix Loc Loc ℂ) : ex ω (prodEmb A) = ∑ t, ∑ t', ω t t' * ∏ x, A x (t' x) (t x) := by
  unfold ex; rw [trace]; exact Finset.sum_congr rfl fun t _ => by rw [diag_apply, mul_apply]; rfl
lemma fill_eq (ω : FOp L) (s s' : Spin L) : fill D ω s s' = ex ω (prodEmb fun x => Mf D (s x) (s' x)) := by
  unfold fill
  have h : ∀ F : Finset (Site L), (if ∀ x ∈ F, s x = false ∧ s' x = false then (1:ℂ) else 0) *
      ex ω (prodEmb fun x => if x ∈ F then 1 - (kb D.v2 D.v2 + kb D.v4 D.v4) else kb (if s' x then D.v4 else D.v2) (if s x then D.v4 else D.v2)) =
      ∑ t, ∑ t', ω t t' * ((∏ x ∈ F, (if s x = false ∧ s' x = false then qloc D else 0) (t' x) (t x)) *
        ∏ x ∈ Finset.univ \ F, kb (vv D (s' x)) (vv D (s x)) (t' x) (t x)) := by
    intro F
    rw [ex_prodEmb, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t' _ => ?_
    have e1 : ∏ x, (if x ∈ F then 1 - (kb D.v2 D.v2 + kb D.v4 D.v4) else kb (if s' x then D.v4 else D.v2) (if s x then D.v4 else D.v2)) (t' x) (t x)
        = (∏ x ∈ F, qloc D (t' x) (t x)) * ∏ x ∈ Finset.univ \ F, kb (vv D (s' x)) (vv D (s x)) (t' x) (t x) := by
      rw [← Finset.prod_sdiff (Finset.subset_univ F), mul_comm]; congr 1
      · exact Finset.prod_congr rfl fun x hx => by rw [if_pos hx]; rfl
      · exact Finset.prod_congr rfl fun x hx => by rw [if_neg (Finset.mem_sdiff.mp hx).2]; rfl
    rw [e1]
    split_ifs with hF
    · rw [one_mul]; congr 2
      exact Finset.prod_congr rfl fun x hx => by rw [if_pos (hF x hx)]
    · push_neg at hF
      obtain ⟨x, hx, h2⟩ := hF
      have z : (if s x = false ∧ s' x = false then qloc D else 0) (t' x) (t x) = 0 := by rw [if_neg (fun h => h2 h.1 h.2)]; rfl
      rw [Finset.prod_eq_zero (f := fun x => (if s x = false ∧ s' x = false then qloc D else 0) (t' x) (t x)) hx z]; simp
  simp only [h]
  rw [ex_prodEmb, Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t' _ => ?_
  rw [← Finset.mul_sum]; congr 1
  have : ∀ x, Mf D (s x) (s' x) (t' x) (t x) = (if s x = false ∧ s' x = false then qloc D else 0) (t' x) (t x) + kb (vv D (s' x)) (vv D (s x)) (t' x) (t x) := fun x => rfl
  simp only [this]
  rw [Finset.prod_add, Finset.powerset_univ]
lemma prod_sum' {κ : Type*} [Fintype κ] (f : Site L → κ → ℂ) : ∏ x, ∑ a, f x a = ∑ s : Site L → κ, ∏ x, f x (s x) := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
/-- `φ(O) = ⟨2|O|2⟩ q + Ô` -/
def phi (D : Local) (O : Matrix Bool Bool ℂ) : Matrix Loc Loc ℂ := ∑ a, ∑ b, O b a • Mf D a b
/-- the dual form of (I3) -/
theorem fill_dual (ω : FOp L) (O : Site L → Matrix Bool Bool ℂ) : ex (fill D ω) (prodEmb O) = ex ω (prodEmb fun x => phi D (O x)) := by
  have h1 : ex (fill D ω) (prodEmb O) = ∑ s : Spin L, ∑ s' : Spin L, ∑ t, ∑ t', ω t t' * ∏ x, (Mf D (s x) (s' x) (t' x) (t x) * O x (s' x) (s x)) := by
    unfold ex; rw [trace]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [diag_apply, mul_apply]
    refine Finset.sum_congr rfl fun s' _ => ?_
    rw [fill_eq, ex_prodEmb, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t' _ => by rw [Finset.prod_mul_distrib, ← mul_assoc]; rfl
  have h2 : ex ω (prodEmb fun x => phi D (O x)) = ∑ t, ∑ t', ω t t' * ∑ s : Spin L, ∑ s' : Spin L, ∏ x, (Mf D (s x) (s' x) (t' x) (t x) * O x (s' x) (s x)) := by
    rw [ex_prodEmb]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun t' _ => ?_
    congr 1
    have e : ∀ x, phi D (O x) (t' x) (t x) = ∑ a, ∑ b, Mf D a b (t' x) (t x) * O x b a := by
      intro x; unfold phi; rw [Matrix.sum_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.sum_apply]; exact Finset.sum_congr rfl fun b _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    simp only [e]
    rw [prod_sum']; exact Finset.sum_congr rfl fun s _ => by rw [prod_sum']
  rw [h1, h2]; simp only [Finset.mul_sum]
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_congr rfl fun s _ => Finset.sum_comm]
  rw [Finset.sum_comm]
end F

section G
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L]
lemma phi_one : phi D 1 = 1 := by
  unfold phi; simp only [Fintype.sum_bool, one_apply]
  unfold Mf qloc vv; simp; abel
lemma phi_b : phi D (fun s s' => if s = false ∧ s' = true then 1 else 0) = kb D.v2 D.v4 := by
  unfold phi; simp only [Fintype.sum_bool]; unfold Mf vv; simp
lemma phi_bd : phi D (fun s s' => if s = true ∧ s' = false then 1 else 0) = kb D.v4 D.v2 := by
  unfold phi; simp only [Fintype.sum_bool]; unfold Mf vv; simp
lemma phi_n : phi D (fun s s' => if s = true ∧ s' = true then 1 else 0) = kb D.v4 D.v4 := by
  unfold phi; simp only [Fintype.sum_bool]; unfold Mf vv; simp
include hD
lemma qloc_sq : qloc D * qloc D = qloc D := by unfold qloc; rw [sub_mul, mul_sub, mul_sub, ploc_sq hD]; simp
omit hD in
lemma qloc_star : (qloc D)ᴴ = qloc D := by unfold qloc; rw [conjTranspose_sub, conjTranspose_one, conjTranspose_add, kb_star, kb_star]
/-- Kraus operators of one site: `none` for the successful part, `some e` for `|2⟩⟨e|q` -/
def kr (D : Local) : Option Loc → Bool → Loc → ℂ
  | none, a, t => (vv D a t : ℂ)
  | some e, a, t => if a = false then qloc D e t else 0
lemma kraus (a b : Bool) (t t' : Loc) : ∑ k, kr D k a t * conj (kr D k b t') = Mf D a b t' t := by
  rw [Fintype.sum_option]
  have h : ∑ e, kr D (some e) a t * conj (kr D (some e) b t') = (if a = false ∧ b = false then qloc D else 0) t' t := by
    cases a <;> cases b <;> simp [kr]
    have := congrFun (congrFun (qloc_sq hD) t') t
    rw [← this, mul_apply]
    refine Finset.sum_congr rfl fun e _ => ?_
    have := congrFun (congrFun (qloc_star (D := D)) t') e
    rw [conjTranspose_apply] at this
    rw [mul_comm]; congr 1
  rw [h]; unfold Mf; rw [Matrix.add_apply, add_comm]; congr 1
  show ((vv D a t : ℝ):ℂ) * conj ((vv D b t' : ℝ):ℂ) = (vv D b t' * vv D a t : ℂ)
  rw [Complex.conj_ofReal, mul_comm]
/-- `ω^fill = ∑ K ω K†` -/
lemma fill_kraus (ω : FOp L) (s s' : Spin L) : fill D ω s s' =
    ∑ k : Site L → Option Loc, ∑ t, ∑ t', (∏ x, kr D (k x) (s x) (t x)) * ω t t' * conj (∏ x, kr D (k x) (s' x) (t' x)) := by
  rw [fill_eq, ex_prodEmb]
  have e1 : ∀ t t', ω t t' * ∏ x, Mf D (s x) (s' x) (t' x) (t x) =
      ∑ k : Site L → Option Loc, (∏ x, kr D (k x) (s x) (t x)) * ω t t' * conj (∏ x, kr D (k x) (s' x) (t' x)) := by
    intro t t'
    simp only [← kraus hD]
    rw [prod_sum', Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.prod_mul_distrib, map_prod]; ring
  simp only [e1]
  rw [Finset.sum_congr rfl fun t (_ : t ∈ Finset.univ) => Finset.sum_comm, Finset.sum_comm]
theorem fill_state {ω : FOp L} (h : IsState ω) : IsState (fill D ω) := by
  constructor
  · ext s s'
    rw [conjTranspose_apply, fill_eq, fill_eq]
    have e1 : ∀ A : FOp L, star (ex ω A) = ex ω Aᴴ := by
      intro A; unfold ex; rw [← trace_conjTranspose, conjTranspose_mul, show ωᴴ = ω from h.herm, trace_mul_comm]
    have e2 : ∀ a b, (Mf D a b)ᴴ = Mf D b a := by
      intro a b; unfold Mf; rw [conjTranspose_add, kb_star]; congr 1
      cases a <;> cases b <;> simp [qloc_star]
    rw [e1, prodEmb_star]; simp only [e2]
  · intro v
    let w : (Site L → Option Loc) → Vec (Fock L) := fun k => WithLp.toLp 2 fun t' => ∑ s', conj (∏ x, kr D (k x) (s' x) (t' x)) * v s'
    have e : ev v (fill D ω) = ∑ k, ev (w k) ω := by
      have e1 : ∀ k, ev (w k) ω = ∑ s, ∑ s', ∑ t, ∑ t', conj (v s) * ((∏ x, kr D (k x) (s x) (t x)) * ω t t' * conj (∏ x, kr D (k x) (s' x) (t' x))) * v s' := by
        intro k
        unfold ev; rw [PiLp.inner_apply]
        have : ∀ t, inner ℂ (w k t) (act ω (w k) t) = ∑ s, ∑ s', ∑ t', conj (v s) * ((∏ x, kr D (k x) (s x) (t x)) * ω t t' * conj (∏ x, kr D (k x) (s' x) (t' x))) * v s' := by
          intro t
          rw [RCLike.inner_apply, act_apply]
          show (∑ t', ω t t' * ∑ s', conj (∏ x, kr D (k x) (s' x) (t' x)) * v s') * conj (∑ s, conj (∏ x, kr D (k x) (s x) (t x)) * v s) = _
          rw [map_sum, mul_comm, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_comm]
          refine Finset.sum_congr rfl fun t' _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun s' _ => by ring
        simp only [this]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_comm]
      simp only [e1]
      unfold ev; rw [PiLp.inner_apply, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [RCLike.inner_apply, act_apply, Finset.sum_mul, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [fill_kraus hD, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun t' _ => by ring
    rw [e, Complex.re_sum]; exact Finset.sum_nonneg fun k _ => h.pos _
  · have h1 := fill_dual (D := D) ω (fun _ => 1)
    have h2 : (prodEmb (fun _ : Site L => (1 : Matrix Bool Bool ℂ)) : SOp L) = 1 := prodEmb_one
    have h3 : (prodEmb (fun _ : Site L => phi D (1 : Matrix Bool Bool ℂ)) : FOp L) = 1 := by simp only [phi_one]; exact prodEmb_one
    rw [h2, h3] at h1; unfold ex at h1; rw [mul_one, mul_one] at h1; rw [h1]; exact h.tr

/-! ## the identities -/
lemma ev_qloc : EvL (qloc D) := by
  intro s s' h; unfold qloc at h; rw [Matrix.sub_apply] at h
  by_cases e : s = s'
  · rw [e]
  · rw [one_apply_ne e, zero_sub, neg_ne_zero] at h; exact ev_p hD s s' h
lemma ev_Mf (a b : Bool) : EvL (Mf D a b) := by
  unfold Mf
  refine EvL.add ?_ (ev_kb hD b a)
  split_ifs
  · exact ev_qloc hD
  · intro s s' h; exact absurd rfl h
/-- covariance of product operators -/
lemma cov_prod {g : Site L ≃ Site L} {U : FOp L} (hU : Im (oT L) g U) (A : Site L → Matrix Loc Loc ℂ) (hA : ∀ x, EvL (A x)) :
    cj U (prodEmb fun x => A (g x)) = prodEmb A := by
  have ins : ∀ (B : Site L → Matrix Loc Loc ℂ) (x : Site L) (X : Finset (Site L)), x ∉ X →
      (prodEmb (fun y => if y ∈ insert x X then B y else 1) : FOp L) = emb x (B x) * prodEmb fun y => if y ∈ X then B y else 1 := by
    intro B x X hx; unfold emb; rw [prodEmb_mul]; congr 1; funext y
    by_cases hy : y = x
    · subst hy; simp [hx]
    · simp [hy]
  have key : ∀ X : Finset (Site L), cj U (prodEmb fun y => if y ∈ X then A (g y) else 1) = prodEmb fun y => if y ∈ X.image g then A y else 1 := by
    intro X
    induction X using Finset.induction_on with
    | empty => simp only [Finset.notMem_empty, if_false, Finset.image_empty, prodEmb_one]; exact cj_one hU.u1
    | insert x X hx ih =>
      rw [ins (fun y => A (g y)) x X hx, cj_mul hU.u2, ih, cov_emb hU (hA _), Finset.image_insert, ins A (g x) _ (fun h => by
        obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h; exact hx (g.injective e ▸ hy))]
  have := key Finset.univ
  simpa [Finset.image_univ_equiv] using this
theorem fill_cov {g : Site L ≃ Site L} {U ω : FOp L} (hU : Im (oT L) g U) (h : cj U ω = ω) : permS g (fill D ω) = fill D ω := by
  ext s s'
  show fill D ω (fun x => s (g x)) (fun x => s' (g x)) = _
  rw [fill_eq, fill_eq, ← ex_cj hU.u2 ω, h]
  rw [cov_prod hD hU (fun x => Mf D (s x) (s' x)) (fun x => ev_Mf hD _ _)]
/-- one-site and two-site products -/
lemma dual2 (ω : FOp L) (x y : Site L) : ex (fill D ω) ((bS L x)ᴴ * bS L y) = ex ω ((D.bF x)ᴴ * D.bF y) := by
  have hbd : (fun s s' : Bool => if s = false ∧ s' = true then (1:ℂ) else 0)ᴴ = fun s s' => if s = true ∧ s' = false then (1:ℂ) else 0 := by
    ext s s'; cases s <;> cases s' <;> simp [conjTranspose_apply]
  unfold bS Local.bF
  rw [emb_star, emb_star, kb_star]
  by_cases h : x = y
  · subst h
    rw [emb_mul, emb_mul, k22 hD]
    have e : (fun s s' : Bool => if s = false ∧ s' = true then (1:ℂ) else 0)ᴴ * (show Matrix Bool Bool ℂ from fun s s' : Bool => if s = false ∧ s' = true then (1:ℂ) else 0) =
        fun s s' => if s = true ∧ s' = true then (1:ℂ) else 0 := by
      rw [hbd]; ext s s'; rw [mul_apply, Fintype.sum_bool]; cases s <;> cases s' <;> simp
    rw [e]; unfold emb; rw [fill_dual]; congr 2; funext z
    split_ifs
    · exact phi_n
    · exact phi_one
  · unfold emb; rw [prodEmb_mul, prodEmb_mul, fill_dual]; congr 2; funext z
    by_cases h1 : z = x
    · subst h1; rw [if_pos rfl, if_pos rfl, if_neg h, if_neg h, mul_one, mul_one, hbd]; exact phi_bd
    · rw [if_neg h1, if_neg h1, one_mul, one_mul]
      split_ifs
      · exact phi_b
      · exact phi_one
omit hD in
lemma ex_add' {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) : ex ρ (A + B) = ex ρ A + ex ρ B := by unfold ex; rw [mul_add, trace_add]
omit hD in
lemma ex_smul' {n : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (c : ℂ) (A : Matrix n n ℂ) : ex ρ (c • A) = c * ex ρ A := by
  unfold ex; rw [mul_smul_comm, trace_smul, smul_eq_mul]
omit hD in
lemma ex_sum' {n ι : Type*} [Fintype n] [DecidableEq n] (ρ : Matrix n n ℂ) (s : Finset ι) (A : ι → Matrix n n ℂ) : ex ρ (∑ i ∈ s, A i) = ∑ i ∈ s, ex ρ (A i) := by
  unfold ex; rw [Finset.mul_sum, trace_sum]
omit hD in
lemma ex_sub' {n : Type*} [Fintype n] [DecidableEq n] (ρ A B : Matrix n n ℂ) : ex ρ (A - B) = ex ρ A - ex ρ B := by unfold ex; rw [mul_sub, trace_sub]
omit hD in
lemma bpbp {C : Type*} [Fintype C] [DecidableEq C] (b : Site L → Matrix C C ℂ) (p : Site L) : (bp b p)ᴴ * bp b p =
    ∑ x, ∑ y, (star (((Nn L)⁻¹ : ℂ) * conj (chi p x)) * (((Nn L)⁻¹ : ℂ) * conj (chi p y))) • ((b x)ᴴ * b y) := by
  have hb : bp b p = ∑ x, (((Nn L)⁻¹ : ℂ) * conj (chi p x)) • b x := by unfold bp; rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun x _ => smul_smul _ _ _
  rw [hb, conjTranspose_sum, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [conjTranspose_smul, smul_mul_smul_comm]
omit hD in
lemma ex_real {n : Type*} [Fintype n] [DecidableEq n] {ρ A : Matrix n n ℂ} (h : Herm ρ) (hA : Herm A) : (ex ρ A).im = 0 := by
  have : conj (ex ρ A) = ex ρ A := by
    unfold ex; rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, show Aᴴ = A from hA, show ρᴴ = ρ from h, trace_mul_comm]
  exact Complex.conj_eq_iff_im.mp this
omit hD in
lemma ex_nonneg {n : Type*} [Fintype n] [DecidableEq n] {ρ A : Matrix n n ℂ} (h : IsState ρ) (hA : ∀ v, 0 ≤ (ev v A).re) : 0 ≤ (ex ρ A).re := by
  have := ex_lower h A 0 (fun v _ => hA v); simpa using this
/-- the count at a failed site -/
lemma n_diff (x : Site L) : (nF x : FOp L) - (D.bF x)ᴴ * D.bF x = D.qF x * nF x * D.qF x := by
  set d : Matrix Loc Loc ℂ := diagonal (fun s : Loc => (((nup s : ℝ) + ndn s) / 2 - 1 : ℝ)) with hd
  have h2 : ∀ (w : Loc → ℝ), d * kb D.v2 w = 0 ∧ kb w D.v2 * d = 0 := by
    intro w
    constructor <;> ext s s'
    · rw [hd, diagonal_mul]; unfold kb
      by_cases h : D.v2 s = 0
      · simp [h]
      · rw [(hD.two s h).1, (hD.two s h).2]; norm_num
    · rw [hd, mul_diagonal]; unfold kb
      by_cases h : D.v2 s' = 0
      · simp [h]
      · rw [(hD.two s' h).1, (hD.two s' h).2]; norm_num
  have h4 : ∀ (w : Loc → ℝ), d * kb D.v4 w = kb D.v4 w ∧ kb w D.v4 * d = kb w D.v4 := by
    intro w
    constructor <;> ext s s'
    · rw [hd, diagonal_mul]; unfold kb
      by_cases h : D.v4 s = 0
      · simp [h]
      · rw [(hD.four s h).1, (hD.four s h).2]; norm_num
    · rw [hd, mul_diagonal]; unfold kb
      by_cases h : D.v4 s' = 0
      · simp [h]
      · rw [(hD.four s' h).1, (hD.four s' h).2]; norm_num
  have e0 : (nF x : FOp L) = emb x d := by
    ext s s'
    unfold nF; rw [emb_entry]
    by_cases h : s = s'
    · subst h; simp [hd]
    · rw [diagonal_apply_ne _ h]; split_ifs with h2
      · rw [hd, diagonal_apply_ne]; intro hx; apply h; funext y; by_cases hy : y = x
        · rw [hy, hx]
        · exact h2 y hy
      · rfl
  have e1 : (D.qF x : FOp L) = emb x (qloc D) := by
    unfold Local.qF Local.pS qloc
    have : ∀ A : Matrix Loc Loc ℂ, (1 : FOp L) - emb x A = emb x (1 - A) := by
      intro A; rw [← emb_one (S := Site L) (V := Loc) x]; ext s s'; simp only [Matrix.sub_apply, emb_entry]; split_ifs <;> simp
    exact this _
  have e2 : ((D.bF x : FOp L))ᴴ * D.bF x = emb x (kb D.v4 D.v4) := by unfold Local.bF; rw [emb_star, kb_star, emb_mul, k22 hD]
  rw [e0, e1, e2, emb_mul, emb_mul, sub_eq_add_neg, ← neg_one_smul ℂ (emb x (kb D.v4 D.v4)), ← emb_smul, ← emb_add]; congr 1
  have a1 : qloc D * d = d - kb D.v4 D.v4 := by unfold qloc; rw [sub_mul, one_mul, add_mul, (h2 _).2, (h4 _).2, zero_add]
  have a2 : kb D.v4 D.v4 * qloc D = 0 := by unfold qloc; rw [mul_sub, mul_one, mul_add, k42 hD, k44 hD, zero_add, sub_self]
  have a3 : d * qloc D = d - kb D.v4 D.v4 := by unfold qloc; rw [mul_sub, mul_one, mul_add, (h2 _).1, (h4 _).1, zero_add]
  rw [a1, sub_mul, a2, a3, sub_zero, neg_one_smul, ← sub_eq_add_neg]
lemma n_form (x : Site L) (w : Vec (Fock L)) : |(ev w (nF x)).re| ≤ 3 * ‖w‖^2 := by
  have h1 : ev w (nF x) = ∑ s, ((((nup (s x) : ℝ) + ndn (s x)) / 2 - 1 : ℝ):ℂ) * ((‖w s‖^2 : ℝ):ℂ) := by
    unfold ev; rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [act_apply, Finset.sum_eq_single s]
    · unfold nF; rw [diagonal_apply_eq, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    · intro t _ ht; unfold nF; rw [diagonal_apply_ne _ (Ne.symm ht), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1, Complex.re_sum, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [← Complex.ofReal_mul, Complex.ofReal_re, abs_mul, abs_of_nonneg (sq_nonneg ‖w s‖)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have u1 : nup (s x) ≤ 4 := (Finset.card_le_univ _).trans (by simp [ZMod.card])
  have u2 : ndn (s x) ≤ 4 := (Finset.card_le_univ _).trans (by simp [ZMod.card])
  have u1' : (nup (s x) : ℝ) ≤ 4 := by exact_mod_cast u1
  have u2' : (ndn (s x) : ℝ) ≤ 4 := by exact_mod_cast u2
  rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (nup (s x)), Nat.cast_nonneg (α := ℝ) (ndn (s x))]
/-- **Lemma I.2** -/
theorem I_2_proof : I_2 D := by
  intro L _ hL ω hω
  have b2 := dual2 hD ω
  refine ⟨fill_state hD hω, fun ht a => ?_, b2, ?_, fun p => ?_, ?_⟩
  · have := ht a (TT a) (tt_impl a)
    exact fill_cov (g := shift a) hD (TT_im a) this
  · unfold HX Exch
    rw [← neg_smul, ← neg_smul, ex_smul', ex_smul', ex_sum', ex_sum']; congr 1
    exact Finset.sum_congr rfl fun e _ => by rw [ex_add', ex_add', b2, b2]
  · rw [bpbp, bpbp, ex_sum', ex_sum']
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ex_sum', ex_sum']; exact Finset.sum_congr rfl fun y _ => by rw [ex_smul', ex_smul', b2]
  · have e1 : ex (fill D ω) (nS L) - ex ω (Qop L) = -∑ x, ex ω (D.qF x * nF x * D.qF x) := by
      unfold nS; rw [Qop_sum, ex_sum', ex_sum', ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [b2, ← n_diff hD, ex_sub']; ring
    rw [e1, norm_neg, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    have hn : Herm (nF x : FOp L) := herm_diag _
    have hq : (D.qF x : FOp L)ᴴ = D.qF x := qF_star x
    have hh : Herm (D.qF x * nF x * D.qF x : FOp L) := by
      unfold Herm; rw [conjTranspose_mul, conjTranspose_mul, hq, show (nF x : FOp L)ᴴ = nF x from hn, mul_assoc]
    have im0 := ex_real hω.herm hh
    have re_eq : ex ω (D.qF x * nF x * D.qF x) = (((ex ω (D.qF x * nF x * D.qF x)).re : ℝ):ℂ) := Complex.ext rfl (by rw [im0, Complex.ofReal_im])
    rw [re_eq, Complex.norm_real, Real.norm_eq_abs]
    have f : ∀ v : Vec (Fock L), (ev v (D.qF x * nF x * D.qF x)).re = (ev (act (D.qF x) v) (nF x)).re := by
      intro v; unfold ev; rw [inner_act_left, hq, ← act_mul, ← act_mul]
    have g1 := ex_nonneg hω (A := (3:ℂ) • D.qF x - D.qF x * nF x * D.qF x) fun v => by
      have h1 := (abs_le.mp (n_form hD x (act (D.qF x) v))).2
      rw [proj_sq (qF_star x) (qF_sq hD x), ← f] at h1
      have : ev v ((3:ℂ) • D.qF x - D.qF x * nF x * D.qF x) = ((3:ℝ):ℂ) * ev v (D.qF x) - ev v (D.qF x * nF x * D.qF x) := by
        unfold ev; rw [act_sub, act_smul, inner_sub_right, inner_smul_right]; norm_num
      rw [this, Complex.sub_re, Complex.re_ofReal_mul]; linarith
    have g2 := ex_nonneg hω (A := (3:ℂ) • D.qF x + D.qF x * nF x * D.qF x) fun v => by
      have h1 := (abs_le.mp (n_form hD x (act (D.qF x) v))).1
      rw [proj_sq (qF_star x) (qF_sq hD x), ← f] at h1
      have : ev v ((3:ℂ) • D.qF x + D.qF x * nF x * D.qF x) = ((3:ℝ):ℂ) * ev v (D.qF x) + ev v (D.qF x * nF x * D.qF x) := by
        unfold ev; rw [act_add, act_smul, inner_add_right, inner_smul_right]; norm_num
      rw [this, Complex.add_re, Complex.re_ofReal_mul]; linarith
    have t3 : ((3:ℂ) * ex ω (D.qF x)).re = 3 * (ex ω (D.qF x)).re := by
      rw [show (3:ℂ) = ((3:ℝ):ℂ) by norm_num, Complex.re_ofReal_mul]
    rw [ex_sub', ex_smul', Complex.sub_re, t3] at g1
    rw [ex_add', ex_smul', Complex.add_re, t3] at g2
    rw [abs_le]; constructor <;> linarith
end G
#print axioms I_2_proof
end FH.HR

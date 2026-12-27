/-
FH.HR_Cov (second encoding of Parts H, I): covariance (Lemma A.5(8), last sentence of I.14, `hcov` of `I_16_of`).
* `exists_im`: every permutation of the plaquettes is implemented by a unitary that fixes the vacuum, so `Implements`, `IsMom`,
  `TransInvF` are not empty notions.
* `cov_Hmu`: `U H_μ U† = H_μ` for every automorphism of the torus graph.
* `hcov_proof`: `IsRhoT ρ → TransInvF ρ`.   * `rhoL_square`: `ρ_L(D_0†D_{gy}) = ρ_L(D_0†D_y)`.
-/
import FH.HR_Emb

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

/-! ## existence of the implementing unitary (second quantisation of a permutation) -/
section Ex
open FH.A
variable {M : Type} [Fintype M] [DecidableEq M] (rk : M → ℕ) (hrk : Function.Injective rk) (e : M ≃ M)
/-- number of pairs of `T` whose order is reversed by `e` -/
def inv (T : Finset M) : ℕ := ∑ a ∈ T, ∑ b ∈ T, if rk a < rk b ∧ rk (e b) < rk (e a) then 1 else 0
/-- `|T⟩ ↦ ±|e T⟩` -/
def UF : Op M := fun T' T => if T' = T.map e.toEmbedding then (-1) ^ inv rk e T else 0
lemma inv_erase {m : M} {T : Finset M} (hm : m ∈ T) :
    inv rk e T = inv rk e (T.erase m) + ∑ b ∈ T.erase m, ((if rk m < rk b ∧ rk (e b) < rk (e m) then 1 else 0)
      + if rk b < rk m ∧ rk (e m) < rk (e b) then 1 else 0) := by
  unfold inv
  rw [← Finset.add_sum_erase _ _ hm, ← Finset.add_sum_erase _ _ hm, if_neg (fun h => lt_irrefl _ h.1), zero_add]
  have : ∀ a ∈ T.erase m, (∑ b ∈ T, if rk a < rk b ∧ rk (e b) < rk (e a) then 1 else 0) =
      (if rk a < rk m ∧ rk (e m) < rk (e a) then 1 else 0) + ∑ b ∈ T.erase m, if rk a < rk b ∧ rk (e b) < rk (e a) then 1 else 0 :=
    fun a _ => (Finset.add_sum_erase _ _ hm).symm
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_add_distrib]; ring
include hrk in
lemma inv_sign {m : M} {T : Finset M} (hm : m ∈ T) :
    ((-1:ℂ)) ^ before rk (e m) (T.map e.toEmbedding) * (-1) ^ inv rk e T = (-1) ^ inv rk e (T.erase m) * (-1) ^ before rk m T := by
  have b1 : before rk m T = ∑ b ∈ T.erase m, if rk b < rk m then 1 else 0 := by
    unfold before; rw [Finset.card_filter, ← Finset.add_sum_erase _ _ hm, if_neg (lt_irrefl _), zero_add]
  have b2 : before rk (e m) (T.map e.toEmbedding) = ∑ b ∈ T.erase m, if rk (e b) < rk (e m) then 1 else 0 := by
    unfold before; rw [Finset.card_filter, Finset.sum_map, ← Finset.add_sum_erase _ _ hm]; simp
  rw [inv_erase rk e hm, b1, b2, ← pow_add, ← pow_add]
  have key : ∀ b ∈ T.erase m, ((if rk (e b) < rk (e m) then 1 else 0) + ((if rk m < rk b ∧ rk (e b) < rk (e m) then 1 else 0)
      + if rk b < rk m ∧ rk (e m) < rk (e b) then 1 else 0)) =
      (if rk b < rk m then 1 else 0) + 2 * (if rk m < rk b ∧ rk (e b) < rk (e m) then 1 else 0) := by
    intro b hb
    have h1 : rk b ≠ rk m := fun h => Finset.ne_of_mem_erase hb (hrk h)
    have h2 : rk (e b) ≠ rk (e m) := fun h => Finset.ne_of_mem_erase hb (e.injective (hrk h))
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with c | c <;>
      simp [a, c, a.le, c.le, not_lt.mpr a.le, not_lt.mpr c.le]
  have s := Finset.sum_congr rfl key
  have e1 : ∀ x y : ℕ, x + (inv rk e (T.erase m) + y) = inv rk e (T.erase m) + (x + y) := fun x y => by ring
  rw [e1, ← Finset.sum_add_distrib, s, Finset.sum_add_distrib, ← Finset.mul_sum, ← add_assoc, pow_add, pow_mul]
  simp
lemma UF_unit : (UF rk e)ᴴ * UF rk e = 1 := by
  ext T T'
  rw [mul_apply]
  simp only [conjTranspose_apply, UF]
  by_cases h : T = T'
  · subst h; rw [one_apply_eq, Finset.sum_eq_single (T.map e.toEmbedding)]
    · simp [← mul_pow]
    · intro b _ hb; rw [if_neg hb]; simp
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [one_apply_ne h]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_cases hb : b = T'.map e.toEmbedding
    · rw [if_neg (c := b = T.map e.toEmbedding)]; · simp
      intro h'; exact h (Finset.map_injective _ (h'.symm.trans hb))
    · rw [if_neg hb, mul_zero]
include hrk in
lemma UF_ann (m : M) : UF rk e * ann rk m = ann rk (e m) * UF rk e := by
  ext V T
  rw [mul_apply, mul_apply]
  by_cases hm : m ∈ T
  · rw [Finset.sum_eq_single (T.erase m), Finset.sum_eq_single (T.map e.toEmbedding)]
    · unfold UF ann; rw [if_pos rfl]
      have h1 : (T.erase m).map e.toEmbedding = (T.map e.toEmbedding).erase (e m) := by
        rw [Finset.map_erase]; rfl
      rw [h1]
      by_cases hV : V = (T.map e.toEmbedding).erase (e m)
      · rw [if_pos hV, if_pos ⟨hm, rfl⟩, if_pos ⟨by simpa using hm, hV⟩]; exact (inv_sign rk hrk e hm).symm
      · simp [hV]
    · intro b _ hb; unfold UF; rw [if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb; unfold ann; rw [if_neg (fun h => hb h.2), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro b _; unfold UF
      by_cases hb : b = T.map e.toEmbedding
      · unfold ann; rw [if_neg, zero_mul]; rintro ⟨h, -⟩; rw [hb] at h; exact hm (by simpa using h)
      · rw [if_neg hb, mul_zero]
    · intro b _; unfold ann; rw [if_neg (fun h => hm h.1), mul_zero]
end Ex

variable {S : Type} [Fintype S] [DecidableEq S]
def vac (S : Type) [Fintype S] [DecidableEq S] : Vec (S → Loc) := WithLp.toLp 2 fun s => if s = (fun _ _ => false) then 1 else 0
/-- every permutation of the sites is implemented, with the vacuum fixed -/
theorem exists_im (o : S → ℕ) (ho : Function.Injective o) (g : S ≃ S) :
    ∃ U : Matrix (S → Loc) (S → Loc) ℂ, Im o g U ∧ act U (vac S) = vac S := by
  let rk := FH.A.rkM o FH.A.rkI1
  have hrk : Function.Injective rk := FH.A.rkM_inj ho
  let e : S × LMode ≃ S × LMode := Equiv.prodCongr g (Equiv.refl _)
  let U : Matrix (S → Loc) (S → Loc) ℂ := (UF rk e).submatrix cfg.symm cfg.symm
  have tU : tr U = UF rk e := by ext a b; simp [tr, U]
  have u2 : Uᴴ * U = 1 := by apply tr_inj; rw [tr_mul, tr_star, tU, UF_unit, tr_one]
  have u1 : U * Uᴴ = 1 := mul_eq_one_comm.mp u2
  refine ⟨U, ⟨u1, u2, fun x m => ?_⟩, ?_⟩
  · have h : U * cOp o x m = cOp o (g x) m * U := by
      apply tr_inj; rw [tr_mul, tr_mul, tU, tr_c o ho, tr_c o ho]; exact UF_ann rk hrk e (x, m)
    rw [h, mul_assoc, u1, mul_one]
  · ext s
    rw [act_apply, Finset.sum_eq_single (fun _ _ => false)]
    · have h0 : cfg.symm (fun (_ : S) (_ : LMode) => false) = (∅ : Finset (S × LMode)) := by
        ext p; simp [cfg]
      show UF rk e (cfg.symm s) (cfg.symm fun _ _ => false) * (if (fun _ _ => false) = (fun (_ : S) (_ : LMode) => false) then 1 else 0) = _
      rw [h0, if_pos rfl, mul_one]; unfold UF
      have : (cfg.symm s = (∅ : Finset (S × LMode)).map e.toEmbedding) ↔ s = fun _ _ => false := by
        rw [Finset.map_empty, ← h0, cfg.symm.injective.eq_iff]
      show _ = if s = (fun _ _ => false) then (1:ℂ) else 0
      by_cases hs : s = fun _ _ => false
      · rw [if_pos (this.mpr hs), if_pos hs]; simp [inv]
      · rw [if_neg (fun h => hs (this.mp h)), if_neg hs]
    · intro b _ hb; show _ * (if b = _ then (1:ℂ) else 0) = 0; rw [if_neg hb, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
lemma Implements.im {L : ℕ} [NeZero L] {g : Site L → Site L} {U : FOp L} (h : Implements L g U) : Im (oT L) g U :=
  ⟨h.1, mul_eq_one_comm.mp h.1, h.2.1⟩

/-! ## covariance of the local operators -/
section loc
variable {D : Local} (hD : D.Good)
lemma EvL.add {A B : Matrix Loc Loc ℂ} (hA : EvL A) (hB : EvL B) : EvL (A + B) := by
  intro s s' h
  by_cases h1 : A s s' = 0
  · exact hB s s' (fun h2 => h (by rw [Matrix.add_apply, h1, h2, add_zero]))
  · exact hA s s' h1
lemma ev_diag (f : Loc → ℂ) : EvL (diagonal f) := fun s s' h => by
  rw [show s = s' by by_contra hc; exact h (diagonal_apply_ne _ hc)]
include hD
lemma nocc2 {s : Loc} (h : D.v2 s ≠ 0) : nocc s = 2 := by rw [nocc_split]; have := hD.two s h; omega
lemma nocc4 {s : Loc} (h : D.v4 s ≠ 0) : nocc s = 4 := by rw [nocc_split]; have := hD.four s h; omega
lemma ev_kb (a b : Bool) : EvL (kb (if a then D.v4 else D.v2) (if b then D.v4 else D.v2)) := by
  intro s s' h; unfold kb at h
  have h1 : (if a then D.v4 else D.v2) s ≠ 0 := fun e => h (by rw [e]; simp)
  have h2 : (if b then D.v4 else D.v2) s' ≠ 0 := fun e => h (by rw [e]; simp)
  have e1 : nocc s % 2 = 0 := by cases a <;> simp at h1 <;> [rw [nocc2 hD h1]; rw [nocc4 hD h1]]
  have e2 : nocc s' % 2 = 0 := by cases b <;> simp at h2 <;> [rw [nocc2 hD h2]; rw [nocc4 hD h2]]
  rw [e1, e2]
lemma ev_p : EvL (kb D.v2 D.v2 + kb D.v4 D.v4) := (ev_kb hD false false).add (ev_kb hD true true)
variable {o : S → ℕ} {g : S ≃ S} {U : Matrix (S → Loc) (S → Loc) ℂ} (hU : Im o g U)
include hU
lemma cov_b (x : S) : cj U (D.bF x) = D.bF (g x) := cov_emb hU (ev_kb hD false true) x
lemma cov_p (x : S) : cj U (D.pS x) = D.pS (g x) := cov_emb hU (ev_p hD) x
lemma cov_q (x : S) : cj U (D.qF x) = D.qF (g x) := by unfold Local.qF; rw [cj_sub, cj_one hU.u1, cov_p hD hU]
lemma PX_insert {x : S} {X : Finset S} (hx : x ∉ X) : (D.PX (insert x X) : Matrix (S → Loc) (S → Loc) ℂ) = D.pS x * D.PX X := by
  unfold Local.PX Local.pS emb; rw [prodEmb_mul]; congr 1; funext y
  by_cases hy : y = x
  · subst hy; simp [hx]
  · simp [hy]
lemma cov_PX (X : Finset S) : cj U (D.PX X) = D.PX (X.image g) := by
  induction X using Finset.induction_on with
  | empty =>
    have : (D.PX ∅ : Matrix (S → Loc) (S → Loc) ℂ) = 1 := by unfold Local.PX; simp [prodEmb_one]
    rw [Finset.image_empty, this, cj_one hU.u1]
  | insert x X hx ih =>
    rw [PX_insert hD hU hx, cj_mul hU.u2, ih, cov_p hD hU, Finset.image_insert, PX_insert hD hU]
    intro h; obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h; exact hx (g.injective e ▸ hy)
lemma cov_QX (X : Finset S) : cj U (D.QX X) = D.QX (X.image g) := by unfold Local.QX; rw [cj_sub, cj_one hU.u1, cov_PX hD hU]
omit hD in
lemma cov_hop (x y : S) (m k : LMode) : cj U ((cOp o x m)ᴴ * cOp o y k) = (cOp o (g x) m)ᴴ * cOp o (g y) k := by
  rw [cj_mul hU.u2, cj_star]; unfold cj; rw [hU.c, hU.c]
omit hD in
lemma cov_hRaw (x : S) : cj U (hRaw o x) = hRaw o (g x) := by
  unfold hRaw
  simp only [cj_add, cj_neg, cj_smul, cj_sum, cj_mul hU.u2 (_ᴴ * _) (_ᴴ * _), cj_star (_ᴴ * _), cov_hop hU]
omit hD in
lemma cov_Wop (r : ℝ) (x y : S) : cj U (Wop o r x y) = Wop o r (g x) (g y) := by
  unfold Wop
  simp only [cj_add, cj_neg, cj_smul, cj_sum, cj_star (_ᴴ * _), cov_hop hU]
omit hD in
lemma cov_Dop (x : S) : cj U (Dop o x) = Dop o (g x) := by
  have h : ∀ y m, cj U (cOp o y m) = cOp o (g y) m := hU.c
  unfold Dop; simp only [cj_sum, cj_smul, cj_sub, cj_mul hU.u2, h]
omit hD in
lemma cov_hx (x : S) : cj U (D.hx o x) = D.hx o (g x) := by
  unfold Local.hx; rw [cj_sub, cj_sub, cj_smul, cj_smul, cj_one hU.u1, cov_hRaw hU, cov_emb hU (ev_diag _)]
omit hD in
lemma cov_RX (X : Finset S) : cj U (D.RX o X) = D.RX o (X.image g) := by
  unfold Local.RX; rw [cj_fcal hU.u1 hU.u2, cj_sum, Finset.sum_image (fun a _ b _ h => g.injective h)]
  simp only [cov_hx hU]
lemma cov_SX (X : Finset S) (A : Matrix (S → Loc) (S → Loc) ℂ) : cj U (D.SX o X A) = D.SX o (X.image g) (cj U A) := by
  unfold Local.SX; simp only [cj_sub, cj_mul hU.u2, cov_RX hU, cov_PX hD hU]
lemma cov_offX (X : Finset S) (A : Matrix (S → Loc) (S → Loc) ℂ) : cj U (D.offX X A) = D.offX (X.image g) (cj U A) := by
  unfold Local.offX; simp only [cj_add, cj_mul hU.u2, cov_PX hD hU, cov_QX hD hU]
end loc

/-! ## automorphisms of the torus graph -/
/-- `gl` is the action on the `2N` links; an orientation may be reversed -/
structure Aut (L : ℕ) (g : Site L ≃ Site L) (gl : Link L ≃ Link L) : Prop where
  h : ∀ e, ((gl e).fst = g e.fst ∧ (gl e).snd = g e.snd) ∨ ((gl e).fst = g e.snd ∧ (gl e).snd = g e.fst)
section tor
variable {D : Local} (hD : D.Good) {L : ℕ} [NeZero L] {g : Site L ≃ Site L} {gl : Link L ≃ Link L} (hg : Aut L g gl)
  {U : FOp L} (hU : Im (oT L) g U)
include hg in
lemma set_im (e : Link L) : e.set.image g = (gl e).set := by
  unfold Link.set; rw [Finset.image_insert, Finset.image_singleton]
  rcases hg.h e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  exact Finset.pair_comm _ _
lemma Wop_symm (r : ℝ) (x y : Site L) : Wop (oT L) r x y = Wop (oT L) r y x := by
  apply tr_inj; rw [tr_Wop, tr_Wop]; exact FH.A.WW_symm _ r x y
include hg hU
lemma cov_We (e : Link L) : cj U (We D L e) = We D L (gl e) := by
  unfold We; rw [cov_Wop hU]
  rcases hg.h e with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  exact Wop_symm _ _ _
lemma cov_Hel (ε : ℝ) : cj U (Hel D L ε) = Hel D L ε := by
  have e0 : Hel D L ε = ∑ x, hRaw (oT L) x + (ε:ℂ) • ∑ e : Link L, We D L e := rfl
  have h1 : ∑ x, hRaw (oT L) (g x) = ∑ x, hRaw (oT L) x := Equiv.sum_comp g fun x => hRaw (oT L) x
  have h2 : ∑ e, We D L (gl e) = ∑ e, We D L e := Equiv.sum_comp gl fun e => We D L e
  rw [e0, cj_add, cj_smul, cj_sum, cj_sum, Finset.sum_congr rfl fun x _ => cov_hRaw hU x,
    Finset.sum_congr rfl fun e _ => cov_We (D := D) hg hU e, h1, h2]
include hD
lemma cov_S1e (e : Link L) : cj U (S1e D L e) = S1e D L (gl e) := by
  unfold S1e; rw [cov_SX hD hU, cov_We hg hU, set_im hg]
lemma cov_S1 : cj U (S1 D L) = S1 D L := by
  unfold S1; rw [cj_sum]; simp only [cov_S1e hD hg hU]; exact Equiv.sum_comp gl fun e => S1e D L e
lemma cov_A2 (e e' : Link L) : cj U (A2 D L e e') = A2 D L (gl e) (gl e') := by
  unfold A2; simp only [cj_sub, cj_mul hU.u2, cj_smul, cov_offX hD hU, cov_We hg hU, cov_S1e hD hg hU, set_im hg]
lemma cov_S2 : cj U (S2 D L) = S2 D L := by
  unfold S2; simp only [cj_sum]
  have : ∀ e e', cj U (if (e.set ∩ e'.set).Nonempty then D.SX (oT L) (e.set ∪ e'.set) (A2 D L e e') else 0)
      = (if ((gl e).set ∩ (gl e').set).Nonempty then D.SX (oT L) ((gl e).set ∪ (gl e').set) (A2 D L (gl e) (gl e')) else 0) := by
    intro e e'
    have h1 : ((gl e).set ∩ (gl e').set).Nonempty ↔ (e.set ∩ e'.set).Nonempty := by
      rw [← set_im hg, ← set_im hg, ← Finset.image_inter _ _ g.injective, Finset.image_nonempty]
    simp only [h1]
    split_ifs
    · rw [cov_SX hD hU, cov_A2 hD hg hU, Finset.image_union, set_im hg, set_im hg]
    · exact cj_zero
  simp only [this]
  rw [Equiv.sum_comp gl fun e => ∑ e', if (e.set ∩ (gl e').set).Nonempty then D.SX (oT L) (e.set ∪ (gl e').set) (A2 D L e (gl e')) else 0]
  exact Finset.sum_congr rfl fun e _ => Equiv.sum_comp gl fun e' => if (e.set ∩ e'.set).Nonempty then D.SX (oT L) (e.set ∪ e'.set) (A2 D L e e') else 0
omit hD hg hU in
lemma cj_uexp {n : Type*} [Fintype n] [DecidableEq n] {U : Matrix n n ℂ} (h1 : U * Uᴴ = 1) (h2 : Uᴴ * U = 1) (A : Matrix n n ℂ) :
    cj U (uexp A) = uexp (cj U A) := by unfold uexp; rw [cj_fcal h1 h2, cj_smul]
lemma cov_Urot (ε : ℝ) : cj U (Urot D L ε) = Urot D L ε := by
  unfold Urot; rw [cj_mul hU.u2, cj_uexp hU.u1 hU.u2, cj_uexp hU.u1 hU.u2, cj_smul, cj_smul, cov_S1 hD hg hU, cov_S2 hD hg hU]
omit hD hg in
lemma nF_emb (x : Site L) : (nF x : FOp L) = emb x (diagonal fun s : Loc => (((nup s : ℝ) + ndn s) / 2 - 1 : ℝ)) := by
  ext s s'
  unfold nF; rw [emb_entry]
  by_cases h : s = s'
  · subst h; simp
  · rw [diagonal_apply_ne _ h]; split_ifs with h2
    · rw [diagonal_apply_ne]; intro hx; apply h; funext y; by_cases hy : y = x
      · rw [hy, hx]
      · exact h2 y hy
    · rfl
omit hD hg in
lemma cov_nF (x : Site L) : cj U (nF x) = nF (g x) := by rw [nF_emb hU, cov_emb hU (ev_diag _), nF_emb hU]
omit hD hg hU in
lemma Qop_sum : Qop L = ∑ x, (nF x : FOp L) := by
  ext s s'
  rw [Matrix.sum_apply]
  by_cases h : s = s'
  · subst h
    unfold Qop nF qtot cnt Nn; simp only [diagonal_apply_eq]
    rw [← Complex.ofReal_sum]; congr 1
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]; push_cast
    simp [Fintype.card_prod, ZMod.card]; ring
  · unfold Qop nF; simp [diagonal_apply_ne _ h]
omit hD hg in
lemma cov_Q : cj U (Qop L) = Qop L := by
  rw [Qop_sum, cj_sum]; simp only [cov_nF hU]; exact Equiv.sum_comp g fun x => (nF x : FOp L)
theorem cov_Hhat (ε : ℝ) : cj U (Hhat D L ε) = Hhat D L ε := by
  unfold Hhat
  simp only [cj_smul, cj_sub, cj_add, cj_mul hU.u2, cj_star, cov_Urot hD hg hU, cov_Hel hg hU, cj_one hU.u1, cov_Q hU]
/-- **`H_μ` is invariant under every automorphism of the torus** -/
theorem cov_Hmu (ε μ : ℝ) : cj U (Hmu D L ε μ) = Hmu D L ε μ := by
  unfold Hmu; rw [cj_sub, cj_smul, cov_Hhat hD hg hU, cov_Q hU]
end tor
#print axioms exists_im
#print axioms cov_Hmu
end FH.HR

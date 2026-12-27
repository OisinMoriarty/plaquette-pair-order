/-
FH.HX_I1: Lemma I.1 in the corrected form `I_1'`, proved from Lemma A.4 (`SW`, `PA2P_ne`, `PA2P_eq`): `I_1_proof`.
-/
import FH.HX_Par

open Matrix
open scoped ComplexConjugate
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HX
open FH.HI FH.HR

lemma sq_le_pow (m : ℕ) : (m:ℝ)^2 ≤ 2 * 2^m := by
  have : ∀ m : ℕ, m^2 ≤ 2 * 2^m := by
    intro m
    rcases Nat.lt_or_ge m 3 with h | h
    · interval_cases m <;> norm_num
    · induction m, h using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ 2 k]; nlinarith
  exact_mod_cast this m
lemma opN_diag {n : Type*} [Fintype n] [DecidableEq n] (d : n → ℂ) {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖d i‖ ≤ c) : opN (diagonal d) ≤ c := by
  refine opN_le hc fun v => ?_
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_sq hc, ← Real.sqrt_mul (sq_nonneg c)]
  refine Real.sqrt_le_sqrt ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
  rw [act_apply, Finset.sum_eq_single i, diagonal_apply_eq, norm_mul, mul_pow]
  · gcongr; exact h i
  · intro j _ hj; rw [diagonal_apply_ne _ hj.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma assemble {n : Type*} [Fintype n] [DecidableEq n] {κ ε J : ℝ} (kJ : κ * ε^2 * (2 * J) = -1) (H A B Z F X T Q : Matrix n n ℂ) (μ : ℝ) :
    ((κ : ℝ):ℂ) • (H + (ε:ℂ) • A + ((ε^2:ℝ):ℂ) • (B + (Z - F - ((2 * J : ℝ):ℂ) • X)) + T - ((ε^2:ℝ):ℂ) • Z) - (μ:ℂ) • Q
      = ((0:ℝ):ℂ) • 1 + (κ:ℂ) • H + X - (μ:ℂ) • Q + (((κ * ε : ℝ):ℂ) • A + (((κ * ε^2 : ℝ):ℂ) • B + ((-(κ * ε^2) : ℝ):ℂ) • F)) + (κ:ℂ) • T := by
  have kJ' : (κ:ℂ) * (ε:ℂ)^2 * (2 * (J:ℂ)) = -1 := by exact_mod_cast kJ
  have : X = -(((κ:ℂ) * (ε:ℂ)^2 * (2 * (J:ℂ))) • X) := by rw [kJ']; simp
  conv_rhs => rw [this]
  push_cast; module
section T
variable {L : ℕ} [NeZero L] {D : Local}
lemma nF_le (x : Site L) : opN (nF x : FOp L) ≤ 3 := by
  unfold nF; refine opN_diag _ (by norm_num) fun s => ?_
  have a : nup (s x) ≤ 4 := by have := Finset.card_filter_le (Finset.univ : Finset (ZMod 4)) (fun j => s x (j,true) = true); rw [Finset.card_univ, ZMod.card] at this; exact this
  have b : ndn (s x) ≤ 4 := by have := Finset.card_filter_le (Finset.univ : Finset (ZMod 4)) (fun j => s x (j,false) = true); rw [Finset.card_univ, ZMod.card] at this; exact this
  have a' : (nup (s x) : ℝ) ≤ 4 := by exact_mod_cast a
  have b' : (ndn (s x) : ℝ) ≤ 4 := by exact_mod_cast b
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  have := Nat.cast_nonneg (α := ℝ) (nup (s x)); have := Nat.cast_nonneg (α := ℝ) (ndn (s x))
  constructor <;> linarith
def cF (D : Local) : ℝ := |D.v0| + |D.f| * 6
lemma cF_nn (D : Local) : 0 ≤ cF D := by unfold cF; positivity
lemma ph_le (e : Link L) : opN (phiE D L e) ≤ cF D := by
  unfold phiE cF
  have a := opN_smul' (D.v0:ℂ) (1 : FOp L); have b := opN_smul' (D.f:ℂ) (nF e.fst + nF e.snd : FOp L)
  rw [Complex.norm_real, Real.norm_eq_abs] at a b
  have c := opN_one (n := Fock L); have d := opN_add (nF e.fst : FOp L) (nF e.snd); have d1 := nF_le e.fst; have d2 := nF_le e.snd
  have := mul_le_mul_of_nonneg_left c (abs_nonneg D.v0)
  have := mul_le_mul_of_nonneg_left (d.trans (add_le_add d1 d2)) (abs_nonneg D.f)
  exact (opN_add _ _).trans (by linarith)
lemma nF_Al {X : Finset (Site L)} {x : Site L} (hx : x ∈ X) : Al (oT L) X false (nF x : FOp L) := by
  rw [nF_emb (TT_im (0 : Site L))]; exact .emb (ev_diag _) hx
lemma ph_al (e : Link L) : Al (oT L) e.set false (phiE D L e) := .add (.smul _ .one) (.smul _ (.add (nF_Al (by simp [Link.set])) (nF_Al (by simp [Link.set]))))
lemma nF_cs (x : Site L) : Cons (nF x : FOp L) := diag_cons _
lemma ph_cs (e : Link L) : Cons (phiE D L e) := (Cons.one.smul _).add (((nF_cs _).add (nF_cs _)).smul _)
lemma nF_hm (x : Site L) : Herm (nF x : FOp L) := by unfold nF Herm; rw [diagonal_conjTranspose]; congr 1; funext s; simp
lemma ph_hm (e : Link L) : Herm (phiE D L e) := (herm_one.rsmul _).add (((nF_hm _).add (nF_hm _)).rsmul _)
/-- `∑_e φ_e = 2N v₀ + 4 f Q` -/
lemma ph_sum : ∑ e, phiE D L e = ((2 * Nn L * D.v0 : ℝ):ℂ) • (1 : FOp L) + ((4 * D.f : ℝ):ℂ) • Qop L := by
  unfold phiE; rw [Finset.sum_add_distrib, ← Finset.smul_sum (r := (D.f:ℂ)), Finset.sum_const, Finset.card_univ]
  have c : Fintype.card (Link L) = Fintype.card (Site L) * 2 := by rw [Fintype.card_prod]; rfl
  have q : ∑ e : Link L, (nF e.fst + nF e.snd : FOp L) = (4:ℂ) • Qop L := by
    have s2 : ∀ j, ∑ x : Site L, (nF (x + e1 L j) : FOp L) = Qop L := fun j => by rw [Qop_sum]; exact Equiv.sum_comp (Equiv.addRight (e1 L j)) fun x => (nF x : FOp L)
    unfold Link.fst Link.snd; rw [Finset.sum_add_distrib, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
    simp only [s2, Fintype.sum_bool]; rw [← Qop_sum]; module
  have hN : ((Fintype.card (Site L) : ℕ) : ℂ) = ((Nn L : ℝ) : ℂ) := by have := card_site (L := L); exact_mod_cast this
  rw [q, c, ← Nat.cast_smul_eq_nsmul ℂ]; push_cast; rw [hN]; module
/-- the bracket of (A13) before the rotation -/
lemma Hel_split (ε : ℝ) : Hel D L ε - ((Nn L * D.E2 : ℝ):ℂ) • 1 - ((2 * D.muAt : ℝ):ℂ) • Qop L = H0 D L + (ε:ℂ) • WW D L := by
  have hN : ((Fintype.card (Site L) : ℕ) : ℂ) = ((Nn L : ℝ) : ℂ) := by have := card_site (L := L); exact_mod_cast this
  have e1 : ∑ x : Site L, (emb x (diagonal fun s : Loc => ((nocc s : ℂ) - 2)) : FOp L) = (2:ℂ) • Qop L := by
    rw [Qop_sum, Finset.smul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
    rw [nF_emb (TT_im (0 : Site L)), ← emb_smul]; congr 1; ext s t
    by_cases h : s = t
    · subst h; rw [Matrix.smul_apply, diagonal_apply_eq, diagonal_apply_eq, nocc_split]; push_cast; rw [smul_eq_mul]; ring
    · rw [Matrix.smul_apply, diagonal_apply_ne _ h, diagonal_apply_ne _ h, smul_zero]
  have e2 : H0 D L = ∑ x, hRaw (oT L) x - ((Nn L * D.E2 : ℝ):ℂ) • 1 - ((2 * D.muAt : ℝ):ℂ) • Qop L := by
    unfold H0 Local.hx; rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Finset.smul_sum, e1, ← Nat.cast_smul_eq_nsmul ℂ, hN, smul_smul, smul_smul]
    push_cast; congr 2; ring
  rw [e2]; unfold Hel WW We; abel
variable (hD : D.Good)
include hD
/-- `(A₂ - off A₂)` summed over all pairs -/
lemma second_order (hL : 3 ≤ L) : ∑ p : Link L × Link L, (A2' D L p - O2 D L p) =
    ∑ p, D.QX (pU p) * A2' D L p * D.QX (pU p) + ((((2 * Nn L * D.v0 : ℝ):ℂ) • (1 : FOp L) + ((4 * D.f : ℝ):ℂ) • Qop L) - ∑ e : Link L, D.QX e.set * phiE D L e * D.QX e.set
      - ((2 * D.Js : ℝ):ℂ) • Exch D.bF) := by
  have each : ∀ p : Link L × Link L, A2' D L p - O2 D L p = D.QX (pU p) * A2' D L p * D.QX (pU p) + (if p.1 = p.2 then D.PX (pU p) * A2' D L p * D.PX (pU p) else 0) := fun p => by
    have dg : A2' D L p - O2 D L p = D.PX (pU p) * A2' D L p * D.PX (pU p) + D.QX (pU p) * A2' D L p * D.QX (pU p) := by
      unfold O2 A2'; split_ifs with h
      · exact FH.AR.diag_part _ _
      · rw [A2_far hD h]; simp
    rw [dg, add_comm]; congr 1; split_ifs with h
    · rfl
    · exact PA2P_ne hD hL h
  rw [Finset.sum_congr rfl fun p _ => each p, Finset.sum_add_distrib]; congr 1
  have dia : ∑ p : Link L × Link L, (if p.1 = p.2 then D.PX (pU p) * A2' D L p * D.PX (pU p) else 0) = ∑ e : Link L, D.PX (e.set ∪ e.set) * A2 D L e e * D.PX (e.set ∪ e.set) := by
    rw [Fintype.sum_prod_type (α₁ := Link L) (α₂ := Link L)]; refine Finset.sum_congr rfl fun e _ => ?_
    simp only; rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]; rfl
  rw [dia, Finset.sum_congr rfl fun e _ => PA2P_eq hD hL e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ph_sum, ← Finset.smul_sum]
  unfold Exch; generalize ∑ e : Link L, ((D.bF e.fst)ᴴ * D.bF e.snd + (D.bF e.snd)ᴴ * D.bF e.fst : FOp L) = X
  push_cast; module
end T

/-- index set of the `Q`-letters -/
abbrev Ix (L : ℕ) := Link L ⊕ ((Link L × Link L) ⊕ Link L)
def ixX {L : ℕ} : Ix L → Finset (Site L) := Sum.elim Link.set (Sum.elim pU Link.set)
def ixB (D : Local) (L : ℕ) [NeZero L] (κ ε : ℝ) : Ix L → FOp L :=
  Sum.elim (fun e => ((κ * ε : ℝ):ℂ) • We D L e) (Sum.elim (fun p => ((κ * ε^2 : ℝ):ℂ) • A2' D L p) fun e => ((-(κ * ε^2) : ℝ):ℂ) • phiE D L e)
def ixF (D : Local) (L : ℕ) [NeZero L] (κ ε : ℝ) (i : Ix L) : FOp L := D.QX (ixX i) * ixB D L κ ε i * D.QX (ixX i)

set_option maxHeartbeats 1000000 in
/-- **Lemma I.1** (corrected statement `I_1'`) -/
theorem I_1_proof {D : Local} (hD : D.Good) : ∃ C1 ε1 : ℝ, 0 ≤ C1 ∧ 0 < ε1 ∧ I_1' D C1 ε1 := by
  obtain ⟨C, ε1, hC, h1, h1', hSW⟩ := SW hD
  have Jne : D.Js ≠ 0 := by have := hD.Jval.2; intro h; rw [h] at this; norm_num at this
  have ha : 0 < D.aStar := by unfold Local.aStar; positivity
  have w0 := wc_nn D; have a0 := aB_nn D; have c0 := cF_nn D
  refine ⟨(16 * wc' D + 1024 * aB D + 16 * cF D + 2 * C) / D.aStar, ε1, by positivity, h1, fun ε h0 hl L nz hE hL μ => ?_⟩
  have e1 : ε ≤ 1 := (hl.trans_le h1').le
  obtain ⟨V, vo, vn, ve⟩ := hSW ε h0 hl L
  set κ : ℝ := (D.aStar * ε^2)⁻¹ with hκ
  have k0 : 0 < κ := by positivity
  have k1 : κ * ε = 1 / (D.aStar * ε) := by rw [hκ]; field_simp
  have k2 : κ * ε^2 = 1 / D.aStar := by rw [hκ]; field_simp
  have k2' : κ * ε^2 ≤ 1 / (D.aStar * ε) := by rw [k2]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  have kJ : κ * ε^2 * (2 * D.Js) = -1 := by
    rw [k2]; unfold Local.aStar; rw [abs_of_neg (by have := hD.Jval.2; norm_num at this ⊢; linarith)]; field_simp
  let eD := (Fintype.equivFin (Ix L)).symm
  let eV := (Fintype.equivFin {X : Finset (Site L) // X.Nonempty}).symm
  -- facts on the letters
  have hal : ∀ i : Ix L, Al (oT L) (ixX i) false (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact .smul _ (We_al e)
    · exact .smul _ (A2_al hD _ _)
    · exact .smul _ (ph_al e)
  have hcs : ∀ i : Ix L, Cons (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact (We_cs e).smul _
    · exact (A2_cs hD _ _).smul _
    · exact (ph_cs e).smul _
  have hhm : ∀ i : Ix L, Herm (ixB D L κ ε i) := by
    rintro (e | p | e)
    · exact (We_hm e).rsmul _
    · exact (A2_herm D L _ _).rsmul _
    · exact (ph_hm e).rsmul _
  have qq : ∀ X, D.QX X * D.QX X = (D.QX X : FOp L) := QX_sq hD
  have hF : ∀ i, opN (ixF D L κ ε i) ≤ opN (ixB D L κ ε i) := fun i => by
    have := tri_le hD (QX_le1 hD (ixX i)) (le_refl (opN (ixB D L κ ε i))) (QX_le1 hD (ixX i)); unfold ixF; linarith
  have hx_q : ∀ x : Site L, D.hx (oT L) x = D.qF x * D.hx (oT L) x * D.qF x := fun x => by
    have a := hx_p hD (o := oT L) x
    have b : D.pS x * D.hx (oT L) x = 0 := by have := congrArg conjTranspose a; rwa [conjTranspose_mul, pS_star, show (D.hx (oT L) x)ᴴ = _ from hx_herm D _ _, conjTranspose_zero] at this
    unfold Local.qF; rw [mul_sub, mul_one, sub_mul, one_mul, b, sub_zero, a, sub_zero]
  refine ⟨0, fun x => (κ:ℂ) • D.hx (oT L) x, _, _, fun i => ixX (eD i), fun i => ixF D L κ ε (eD i), fun i => (eV i).1, fun i => (κ:ℂ) • V (eV i).1, ?_, fun x => ⟨?_, ?_, ?_, ?_, fun v => ?_⟩, fun i => ⟨?_, ?_, ?_, ?_⟩, fun i => ⟨?_, ?_, ?_, (eV i).2⟩, fun x => ?_, fun x => ?_⟩
  · -- the identity
    have sV : ∑ i, (κ:ℂ) • V (eV i).1 = (κ:ℂ) • tot V := by
      rw [Equiv.sum_comp eV (fun X => (κ:ℂ) • V X.1), ← Finset.smul_sum]; congr 1; unfold tot
      refine (Finset.sum_map Finset.univ (Function.Embedding.subtype fun X : Finset (Site L) => X.Nonempty) V).symm.trans (Finset.sum_subset (Finset.subset_univ _) fun X _ hX => ?_)
      have : X = ∅ := by
        by_contra hc; exact hX (Finset.mem_map.mpr ⟨⟨X, Finset.nonempty_iff_ne_empty.mpr hc⟩, Finset.mem_univ _, rfl⟩)
      rw [this]; exact vo.emp
    have sD : ∑ i, ixF D L κ ε (eD i) = ((κ * ε : ℝ):ℂ) • ∑ e, (We D L e - Oe D L e) + (((κ * ε^2 : ℝ):ℂ) • ∑ p, D.QX (pU p) * A2' D L p * D.QX (pU p) + ((-(κ * ε^2) : ℝ):ℂ) • ∑ e : Link L, D.QX e.set * phiE D L e * D.QX e.set) := by
      rw [Equiv.sum_comp eD (ixF D L κ ε), Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun e _ => ?_
        have d := FH.AR.diag_part (D.PX e.set) (We D L e)
        rw [PWP hD (by omega) e, zero_add] at d
        show D.QX e.set * (_ • We D L e) * D.QX e.set = _
        rw [mul_smul_comm, smul_mul_assoc]; congr 1; exact d.symm
      · congr 1 <;> refine Finset.sum_congr rfl fun e _ => ?_
        · show D.QX (pU e) * (_ • A2' D L e) * D.QX (pU e) = _; rw [mul_smul_comm, smul_mul_assoc]
        · show D.QX e.set * (_ • phiE D L e) * D.QX e.set = _; rw [mul_smul_comm, smul_mul_assoc]
    have cjd : Urot D L ε * (Hel D L ε - ((Nn L * D.E2 : ℝ):ℂ) • 1 - ((2 * D.muAt : ℝ):ℂ) • Qop L) * (Urot D L ε)ᴴ = cj (Urot D L ε) (H0 D L + (ε:ℂ) • WW D L) := by rw [Hel_split]; rfl
    unfold Hmu Hhat; rw [cjd, ve, second_order hD (by omega), sV, sD, ← Finset.smul_sum, ← hκ]
    exact assemble kJ _ _ _ _ _ _ _ _ _
  · exact (hx_herm D _ _).rsmul _
  · exact (Al.smul _ (Al.hx x (Finset.mem_singleton_self x))).even
  · exact ((hx_cons _ x).smul _).commQ
  · rw [mul_smul_comm, smul_mul_assoc, ← hx_q]
  · have g := hx_gap hD (o := oT L) x v
    have e : ev v ((κ:ℂ) • D.hx (oT L) x) = (κ:ℂ) * ev v (D.hx (oT L) x) := by unfold ev; rw [act_smul, inner_smul_right]
    rw [e, Complex.re_ofReal_mul]
    have : D.g / ε^2 = κ * 0.018 := by rw [hκ]; unfold Local.g; field_simp
    rw [this, mul_assoc]; exact mul_le_mul_of_nonneg_left g k0.le
  · show Herm (D.QX _ * _ * D.QX _); unfold Herm
    rw [conjTranspose_mul, conjTranspose_mul, show (D.QX (ixX (eD i)))ᴴ = _ from QX_herm D _, show (ixB D L κ ε (eD i))ᴴ = _ from hhm _, mul_assoc]
  · have q := Al.QX (o := oT L) hD (X := ixX (eD i)); exact ((q.mul' (hal _)).mul' q).even
  · exact (((QX_cons hD _).mul (hcs _)).mul (QX_cons hD _)).commQ
  · show D.QX _ * _ * D.QX _ = D.QX _ * (D.QX _ * _ * D.QX _) * D.QX _
    simp only [mul_assoc, qq]; simp only [← mul_assoc, qq]
  · exact (show Herm (V (eV i).1) by simpa using vo.sy (eV i).1).rsmul _
  · exact (Al.smul _ (vo.al _)).even
  · exact ((vo.cs _).smul _).commQ
  · -- incident sums of the `Q`-letters
    rw [Equiv.sum_comp eD fun i => if x ∈ ixX i then ((ixX i).card:ℝ)^2 * opN (ixF D L κ ε i) else 0, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have ke : 0 < 1 / (D.aStar * ε) := by positivity
    have s1 : ∀ e : Link L, (if x ∈ e.set then (e.set.card:ℝ)^2 * opN (ixF D L κ ε (.inl e)) else 0) ≤ if x ∈ e.set then 2^2 * (1 / (D.aStar * ε) * wc' D) else 0 := fun e => by
      split_ifs
      · refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast set_card e) 2) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), k1]; exact mul_le_mul_of_nonneg_left (We_le e) ke.le
      · exact le_rfl
    have s3 : ∀ e : Link L, (if x ∈ e.set then (e.set.card:ℝ)^2 * opN (ixF D L κ ε (.inr (.inr e))) else 0) ≤ if x ∈ e.set then 2^2 * (1 / (D.aStar * ε) * cF D) else 0 := fun e => by
      split_ifs
      · refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast set_card e) 2) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
        rw [Complex.norm_real, norm_neg, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul k2' (ph_le e) (opN_nonneg _) ke.le
      · exact le_rfl
    have s2 : ∀ p : Link L × Link L, (if x ∈ pU p then ((pU p).card:ℝ)^2 * opN (ixF D L κ ε (.inr (.inl p))) else 0) ≤ if x ∈ p.1.set ∪ p.2.set ∧ Mt p.1 p.2 then 4^2 * (1 / (D.aStar * ε) * aB D) else 0 := fun p => by
      by_cases hm : Mt p.1 p.2
      · by_cases hx : x ∈ pU p
        · rw [if_pos hx, if_pos ⟨hx, hm⟩]
          refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast pU_card p) 2) ((hF _).trans ((opN_smul' _ _).trans ?_)) (opN_nonneg _) (by positivity)
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]; exact mul_le_mul k2' (A2_le hD _ _) (opN_nonneg _) ke.le
        · rw [if_neg hx, if_neg fun h => hx h.1]
      · have z : ixF D L κ ε (.inr (.inl p)) = 0 := by
          show D.QX (pU p) * (_ • A2 D L p.1 p.2) * D.QX (pU p) = 0; rw [A2_far hD hm]; simp
        rw [z, opN_zero', mul_zero, ite_self, if_neg fun h => hm h.2]
    have t1 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s1 e).trans (edges_at x (by positivity))
    have t2 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s2 e).trans (pairs_at x (by positivity))
    have t3 := (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => s3 e).trans (edges_at x (by positivity))
    refine (add_le_add t1 (add_le_add t2 t3)).trans ?_
    rw [div_div]
    have : (16 * wc' D + 1024 * aB D + 16 * cF D + 2 * C) / (D.aStar * ε) = 1 / (D.aStar * ε) * (16 * wc' D + 1024 * aB D + 16 * cF D + 2 * C) := by ring
    rw [this]; nlinarith [mul_nonneg ke.le hC]
  · -- incident sums of `V`
    rw [Equiv.sum_comp eV fun X => if x ∈ X.1 then (X.1.card:ℝ)^2 * opN ((κ:ℂ) • V X.1) else 0]
    have s : ∑ X : {X : Finset (Site L) // X.Nonempty}, (if x ∈ X.1 then (X.1.card:ℝ)^2 * opN ((κ:ℂ) • V X.1) else 0) ≤ ∑ X : Finset (Site L), (if x ∈ X then (X.card:ℝ)^2 * opN ((κ:ℂ) • V X) else 0) := by
      refine (Finset.sum_map Finset.univ (Function.Embedding.subtype _) fun X : Finset (Site L) => if x ∈ X then (X.card:ℝ)^2 * opN ((κ:ℂ) • V X) else 0).symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun X _ _ => ?_)
      split_ifs
      · have := opN_nonneg ((κ:ℂ) • V X); positivity
      · exact le_rfl
    refine s.trans ?_
    calc _ ≤ ∑ X : Finset (Site L), 2 * κ * (if x ∈ X then 2^X.card * opN (V X) else 0) := by
          refine Finset.sum_le_sum fun X _ => ?_
          split_ifs
          · have a := sq_le_pow X.card; have b := opN_smul' (κ:ℂ) (V X)
            rw [Complex.norm_real, Real.norm_of_nonneg k0.le] at b
            calc _ ≤ (2 * 2^X.card) * (κ * opN (V X)) := mul_le_mul a b (opN_nonneg _) (by positivity)
              _ = _ := by ring
          · simp
      _ ≤ 2 * κ * (C * ε^3) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (vn x) (by positivity)
      _ = 2 * C / D.aStar * ε := by rw [hκ]; field_simp
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ ha.le) h0.le; linarith
#print axioms I_1_proof
end FH.HX

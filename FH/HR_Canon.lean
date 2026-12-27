/-
FH.HR_Canon (second encoding of Parts H, I): the ground states of I.0 exist and have the symmetries used in Part I.
* `exists_rhoL`, `exists_rhoT`: `ρ_L` and `ρ̃` exist (even `L`), and are unique.
* `hcov_proof`: hypothesis `hcov` of `I_16_of`.   * `mom_basis`: `ρ̃` is the average over an orthonormal basis of momentum vectors.
(`U ρ_L U†` and the square group: FH/HR_Rho.lean.)
-/
import FH.HR_Joint

open Matrix
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.HR
open FH.HI

/-! ## the sector -/
section Sec
variable (L : ℕ) [NeZero L]
def secSub : Submodule ℂ (Vec (Fock L)) where
  carrier := {v | Sector L v}
  zero_mem' := fun s h => absurd rfl h
  add_mem' := fun {v w} hv hw s h => by
    by_cases h1 : v s = 0
    · exact hw s (fun h2 => h (by rw [PiLp.add_apply, h1, h2, add_zero]))
    · exact hv s h1
  smul_mem' := fun c v hv s h => hv s (fun h1 => h (by rw [PiLp.smul_apply, h1, smul_zero]))
lemma mem_sec {v : Vec (Fock L)} : v ∈ secSub L ↔ Sector L v := Iff.rfl
/-- a pattern with `k` up and `k` down electrons, `k = 1, 2` -/
def pat (two : Bool) : Loc := fun m => decide (m.1 = 0) || (two && decide (m.1 = 1))
lemma pat_num : ∀ b, nup (pat b) = (if b then 2 else 1) ∧ ndn (pat b) = (if b then 2 else 1) := by
  intro b; unfold nup ndn pat; cases b <;> decide
lemma sec_ne (hL : Even L) : secSub L ≠ ⊥ := by
  obtain ⟨k, hk⟩ := hL
  have hc : Fintype.card (Site L) = 2 * (2 * k * k) := by rw [Fintype.card_prod, ZMod.card, hk]; ring
  obtain ⟨A, -, hA⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Site L))) (n := 2 * k * k) (by
    rw [Finset.card_univ, hc]; omega)
  let s : Fock L := fun x => pat (decide (x ∈ A))
  have num : ∀ f : Loc → ℕ, (∀ b, f (pat b) = if b then 2 else 1) → 2 * cnt f s = 3 * L^2 := by
    intro f hf
    have : cnt f s = ∑ x : Site L, (1 + if x ∈ A then 1 else 0) := by
      unfold cnt; refine Finset.sum_congr rfl fun x _ => ?_
      show f (pat (decide (x ∈ A))) = _; rw [hf]; by_cases hx : x ∈ A <;> simp [hx]
    rw [this, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, hc, ← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.univ_inter, hA, hk]
    simp; ring
  intro h
  have hv : (WithLp.toLp 2 fun t => if t = s then (1:ℂ) else 0 : Vec (Fock L)) ∈ secSub L := by
    intro t ht
    have : t = s := by by_contra hc; exact ht (if_neg hc)
    rw [this]; exact ⟨num nup fun b => (pat_num b).1, num ndn fun b => (pat_num b).2⟩
  rw [h, Submodule.mem_bot] at hv
  have := congrArg (fun v : Vec (Fock L) => v s) hv
  simp at this
variable {L}
lemma sec_inv {A : FOp L} (h : Cons A) : FH.HR.Inv (secSub L) A := by
  intro v hv s hs
  rw [act_apply] at hs
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have e := h.entry (left_ne_zero_of_mul ht)
  have := hv t (right_ne_zero_of_mul ht)
  unfold cc2 at e; rw [Prod.mk.injEq] at e; rw [e.1, e.2]; exact this

/-- `secMin` is the lowest eigenvalue in the sector -/
theorem secMin_eq {H : FOp L} {l : ℝ} {v : Vec (Fock L)} (hv : Sector L v) (h1 : ‖v‖ = 1) (h2 : act H v = (l:ℂ) • v)
    (h3 : ∀ w, Sector L w → l * ‖w‖^2 ≤ (ev w H).re) : secMin L H = l := by
  have hl : (ev v H).re = l := by
    unfold ev; rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
  refine le_antisymm (csInf_le ⟨l, ?_⟩ ⟨v, h1, hv, hl.symm⟩) (le_csInf ⟨_, v, h1, hv, rfl⟩ ?_)
  · rintro _ ⟨w, w1, w2, rfl⟩; have := h3 w w2; rwa [w1, one_pow, mul_one] at this
  · rintro _ ⟨w, w1, w2, rfl⟩; have := h3 w w2; rwa [w1, one_pow, mul_one] at this
theorem secMin_att (hL : Even L) {H : FOp L} (hH : Herm H) (hc : Cons H) :
    ∃ v, Sector L v ∧ ‖v‖ = 1 ∧ act H v = (secMin L H : ℂ) • v ∧ ∀ w, Sector L w → secMin L H * ‖w‖^2 ≤ (ev w H).re := by
  obtain ⟨l, v, a, b, c, d⟩ := low_eig hH (sec_inv hc) (sec_ne L hL)
  have := secMin_eq a b c d
  exact ⟨v, a, b, by rw [this]; exact c, by rw [this]; exact d⟩
/-- the lowest eigenspace in the sector as a submodule -/
def low (H : FOp L) : Submodule ℂ (Vec (Fock L)) := secSub L ⊓ LinearMap.ker (toEuclideanLin H - (secMin L H : ℂ) • LinearMap.id)
lemma mem_low {H : FOp L} {v : Vec (Fock L)} : v ∈ low H ↔ Sector L v ∧ act H v = (secMin L H : ℂ) • v := by
  simp only [low, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, sub_eq_zero]
  rfl
/-- the normalised projection onto the lowest eigenspace exists, with a basis of joint eigenvectors of any commuting family
that leaves this space invariant -/
theorem exists_low (hL : Even L) {H : FOp L} (hH : Herm H) (hc : Cons H) {𝒯 : Set (FOp L)} (h𝒯 : CF 𝒯) (hi : ∀ A ∈ 𝒯, FH.HR.Inv (low H) A) :
    ∃ (d : ℕ) (χ : Fin d → Vec (Fock L)), 0 < d ∧ Orthonormal ℂ χ ∧ (∀ i, χ i ∈ low H ∧ JE 𝒯 (χ i)) ∧
      IsNormProj (((d:ℂ)⁻¹) • ∑ i, vst (χ i)) {v | Sector L v ∧ act H v = (secMin L H : ℂ) • v} := by
  obtain ⟨d, χ, ho, hχ, hs⟩ := joint_basis h𝒯 (low H) hi
  have hd : 0 < d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · exfalso
      obtain ⟨v, a, b, c, -⟩ := secMin_att hL hH hc
      have : v ∈ low H := mem_low.mpr ⟨a, c⟩
      rw [hs, Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at this
      rw [this, norm_zero] at b; exact zero_ne_one b
    · exact h
  refine ⟨d, χ, hd, ho, hχ, d, χ, hd, ho, fun i => mem_low.mp (hχ i).1, fun v hv => ?_, rfl⟩
  rw [← hs]; exact mem_low.mpr hv
end Sec

lemma cf_empty {n : Type*} [Fintype n] [DecidableEq n] : CF (∅ : Set (Matrix n n ℂ)) := ⟨fun _ h => h.elim, fun _ h => h.elim⟩
/-- `ρ_L` exists -/
theorem exists_rhoL (D : Local) (L : ℕ) [NeZero L] (hL : Even L) (ε : ℝ) : ∃ ρ, IsRhoL D L ε ρ := by
  obtain ⟨d, χ, -, -, -, h⟩ := exists_low hL (Hel_herm D L ε) (Hel_cons L ε) cf_empty (fun _ h => h.elim)
  exact ⟨_, h⟩
theorem exists_rhoT {D : Local} (hD : D.Good) (L : ℕ) [NeZero L] (hL : Even L) (ε μ : ℝ) : ∃ ρ, IsRhoT D L ε μ ρ := by
  obtain ⟨d, χ, -, -, -, h⟩ := exists_low hL (Hmu_herm D L ε μ) (Hmu_cons hD L ε μ) cf_empty (fun _ h => h.elim)
  exact ⟨_, h⟩

/-! ## uniqueness of the implementing unitary -/
section Uni
variable {S : Type} [Fintype S] [DecidableEq S] {o : S → ℕ}
def ket (s : S → Loc) : Vec (S → Loc) := WithLp.toLp 2 fun t => if t = s then 1 else 0
lemma act_ket (A : Matrix (S → Loc) (S → Loc) ℂ) (s t : S → Loc) : act A (ket s) t = A t s := by
  rw [act_apply, Finset.sum_eq_single s]
  · simp [ket]
  · intro b _ hb; simp [ket, hb]
  · intro h; exact absurd (Finset.mem_univ _) h
def tot (s : S → Loc) : ℕ := ∑ x, nocc (s x)
/-- every configuration except the vacuum is `±c†` of one with fewer electrons -/
lemma ket_step {s : S → Loc} {x : S} {m : LMode} (h : s x m = true) :
    ∃ z : ℂ, ket s = z • act (cOp o x m)ᴴ (ket (rem s x m)) := by
  set c := cOp o x m (rem s x m) s with hc
  have hval : c = _ := cOp_entry o x m (rem s x m) s
  rw [if_pos ⟨h, rfl⟩] at hval
  have hne : c ≠ 0 := by
    rw [hval]; refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun y _ => ?_) (by unfold sgn; exact pow_ne_zero _ (by norm_num))
    split_ifs
    · unfold sgn; exact pow_ne_zero _ (by norm_num)
    · exact one_ne_zero
  have hne' : star c ≠ 0 := star_ne_zero.mpr hne
  refine ⟨(star c)⁻¹, ?_⟩
  ext t
  rw [PiLp.smul_apply, act_ket, conjTranspose_apply, smul_eq_mul]
  by_cases ht : t = s
  · subst ht; show (if t = t then (1:ℂ) else 0) = _; rw [if_pos rfl]; exact (inv_mul_cancel₀ hne').symm
  · show (if t = s then (1:ℂ) else 0) = _
    rw [if_neg ht, cOp_entry, if_neg, star_zero, mul_zero]
    rintro ⟨h1, h2⟩; apply ht
    funext y i
    have := congrFun (congrFun h2 y) i
    by_cases hy : y = x
    · subst hy
      by_cases hi : i = m
      · subst hi; rw [h, h1]
      · simp [rem, hi] at this; exact this.symm
    · simp [rem, hy] at this; exact this.symm
theorem im_unique {g : S → S} {U V : Matrix (S → Loc) (S → Loc) ℂ} (hU : Im o g U) (hV : Im o g V)
    (h1 : act U (vac S) = vac S) (h2 : act V (vac S) = vac S) : U = V := by
  have step : ∀ (W : Matrix (S → Loc) (S → Loc) ℂ), Im o g W → ∀ x m, W * (cOp o x m)ᴴ = (cOp o (g x) m)ᴴ * W := by
    intro W hW x m
    have := congrArg conjTranspose (hW.c x m)
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this
    rw [← this, mul_assoc, mul_assoc, hW.u2, mul_one]
  have key : ∀ (k : ℕ) (s : S → Loc), tot s ≤ k → act U (ket s) = act V (ket s) := by
    intro k
    have base : ∀ s : S → Loc, (∀ x m, s x m = false) → act U (ket s) = act V (ket s) := by
      intro s h
      have : ket s = vac S := by
        have : s = fun _ _ => false := by funext x m; exact h x m
        rw [this]; rfl
      rw [this, h1, h2]
    induction k with
    | zero =>
      intro s hs
      refine base s fun x m => ?_
      have : nocc (s x) = 0 := by
        have := Finset.single_le_sum (f := fun x => nocc (s x)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
        have h2 : ∑ x, nocc (s x) ≤ 0 := hs
        exact Nat.le_zero.mp (this.trans h2)
      unfold nocc at this; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      simpa using this (Finset.mem_univ m)
    | succ k ih =>
      intro s hs
      by_cases h : ∀ x m, s x m = false
      · exact base s h
      · push_neg at h; obtain ⟨x, m, hm⟩ := h
        have hm : s x m = true := by simpa using hm
        obtain ⟨z, hz⟩ := ket_step (o := o) hm
        have hlt : tot (rem s x m) ≤ k := by
          have a := cnt_rem nocc s x m
          have b := nup_upd (s x) m.1 m.2 hm; have c := ndn_upd (s x) m.1 m.2 hm
          have e1 := nocc_split (s x); have e2 := nocc_split (Function.update (s x) m false)
          have e3 : cnt nocc (rem s x m) = tot (rem s x m) := rfl
          have e4 : cnt nocc s = tot s := rfl
          rw [show (m.1, m.2) = m from rfl] at b c
          cases hb : m.2 <;> simp [hb] at b c <;> omega
        rw [hz, act_vsmul, act_vsmul, ← act_mul, ← act_mul, step U hU, step V hV, act_mul, act_mul, ih _ hlt]
  ext t s
  have := congrArg (fun v : Vec (S → Loc) => v t) (key _ s le_rfl)
  simpa only [act_ket] using this
end Uni

/-! ## translations and the ground space -/
section Tr
variable {L : ℕ} [NeZero L]
def shift (a : Site L) : Site L ≃ Site L := Equiv.addRight a
def shiftL (a : Site L) : Link L ≃ Link L := Equiv.prodCongr (Equiv.addRight a) (Equiv.refl _)
lemma shift_aut (a : Site L) : Aut L (shift a) (shiftL a) := ⟨fun e => Or.inl ⟨rfl, by
  show e.1 + a + e1 L e.2 = e.1 + e1 L e.2 + a; abel⟩⟩
lemma nup_diag : Nup (Site L) = ∑ x, emb x (diagonal fun s : Loc => (nup s : ℂ)) := by
  ext s s'
  rw [Matrix.sum_apply]; unfold Nup
  by_cases h : s = s'
  · subst h; simp [emb_entry, cnt]
  · rw [diagonal_apply_ne _ h, Finset.sum_eq_zero]
    intro x _; rw [emb_entry]; split_ifs with h2
    · rw [diagonal_apply_ne]; intro hx; apply h; funext y; by_cases hy : y = x
      · rw [hy, hx]
      · exact h2 y hy
    · rfl
lemma ndn_diag : Ndn (Site L) = ∑ x, emb x (diagonal fun s : Loc => (ndn s : ℂ)) := by
  ext s s'
  rw [Matrix.sum_apply]; unfold Ndn
  by_cases h : s = s'
  · subst h; simp [emb_entry, cnt]
  · rw [diagonal_apply_ne _ h, Finset.sum_eq_zero]
    intro x _; rw [emb_entry]; split_ifs with h2
    · rw [diagonal_apply_ne]; intro hx; apply h; funext y; by_cases hy : y = x
      · rw [hy, hx]
      · exact h2 y hy
    · rfl
lemma im_cons {g : Site L ≃ Site L} {U : FOp L} (hU : Im (oT L) g U) : U * Nup (Site L) = Nup (Site L) * U ∧ U * Ndn (Site L) = Ndn (Site L) * U := by
  have back : ∀ A : FOp L, cj U A = A → U * A = A * U := by
    intro A h; unfold cj at h
    calc _ = U * A * (Uᴴ * U) := by rw [hU.u2, mul_one]
      _ = _ := by rw [← mul_assoc, h]
  constructor
  · apply back; rw [nup_diag, cj_sum]; simp only [cov_emb hU (ev_diag _)]
    exact Equiv.sum_comp g fun x => emb x (diagonal fun s : Loc => (nup s : ℂ))
  · apply back; rw [ndn_diag, cj_sum]; simp only [cov_emb hU (ev_diag _)]
    exact Equiv.sum_comp g fun x => emb x (diagonal fun s : Loc => (ndn s : ℂ))
lemma cons_of {A : FOp L} (h1 : A * Nup (Site L) = Nup (Site L) * A) (h2 : A * Ndn (Site L) = Ndn (Site L) * A) : Cons A :=
  Cons.of_entry fun s s' h => by
    have a := CD.entry (f := fun s => (cnt nup s : ℂ)) h1 h
    have b := CD.entry (f := fun s => (cnt ndn s : ℂ)) h2 h
    unfold cc2; rw [Prod.mk.injEq]; exact ⟨Nat.cast_injective (R := ℂ) a, Nat.cast_injective (R := ℂ) b⟩
lemma im_consU {g : Site L ≃ Site L} {U : FOp L} (hU : Im (oT L) g U) : Cons U := cons_of (im_cons hU).1 (im_cons hU).2
lemma cj_comm {n : Type*} [Fintype n] [DecidableEq n] {U A : Matrix n n ℂ} (h2 : Uᴴ * U = 1) (h : cj U A = A) : U * A = A * U ∧ Uᴴ * A = A * Uᴴ := by
  have h1 : U * Uᴴ = 1 := mul_eq_one_comm.mp h2
  unfold cj at h
  constructor
  · calc _ = U * A * (Uᴴ * U) := by rw [h2, mul_one]
      _ = _ := by rw [← mul_assoc, h]
  · calc _ = Uᴴ * (U * A * Uᴴ) := by rw [h]
      _ = (Uᴴ * U) * A * Uᴴ := by simp only [mul_assoc]
      _ = _ := by rw [h2, one_mul]
/-- an implementer that commutes with `H` leaves the lowest space invariant, with its adjoint -/
lemma low_inv {g : Site L ≃ Site L} {U H : FOp L} (hU : Im (oT L) g U) (h : cj U H = H) : FH.HR.Inv (low H) U ∧ FH.HR.Inv (low H) Uᴴ := by
  obtain ⟨c1, c2⟩ := cj_comm hU.u2 h
  constructor
  · intro v hv; obtain ⟨a, b⟩ := mem_low.mp hv
    exact mem_low.mpr ⟨sec_inv (im_consU hU) v a, by rw [← act_mul, ← c1, act_mul, b, act_vsmul]⟩
  · intro v hv; obtain ⟨a, b⟩ := mem_low.mp hv
    exact mem_low.mpr ⟨sec_inv (im_consU hU).star v a, by rw [← act_mul, ← c2, act_mul, b, act_vsmul]⟩
/-- the normalised projection onto the lowest space is invariant -/
theorem low_cov {g : Site L ≃ Site L} {U H ρ : FOp L} (hU : Im (oT L) g U) (h : cj U H = H)
    (hρ : IsNormProj ρ {v | Sector L v ∧ act H v = (secMin L H : ℂ) • v}) : cj U ρ = ρ := by
  obtain ⟨a, b⟩ := low_inv hU h
  exact normProj_unique (normProj_conj hU.u2 hρ (fun v hv => mem_low.mp (a v (mem_low.mpr hv))) (fun v hv => mem_low.mp (b v (mem_low.mpr hv)))) hρ

variable {D : Local} (hD : D.Good)
include hD
/-- **`hcov` of `I_16_of`** -/
theorem hcov_proof : ∀ (L : ℕ) (_ : NeZero L) (ε μ : ℝ) (ρ : FOp L), Even L → 4 ≤ L → IsRhoT D L ε μ ρ → TransInvF ρ := by
  intro L _ ε μ ρ _ _ h a U hU
  have hU' : Im (oT L) (shift a) U := Implements.im hU
  exact low_cov hU' (cov_Hmu hD (shift_aut a) hU' ε μ) h

/-! ### momentum basis -/
omit hD in
/-- the chosen translation operators -/
def TT (a : Site L) : FOp L := (exists_im (oT L) (oT_inj L) (shift a)).choose
omit hD in
lemma TT_im (a : Site L) : Im (oT L) (shift a) (TT a) := (exists_im (oT L) (oT_inj L) (shift a)).choose_spec.1
omit hD in
lemma TT_vac (a : Site L) : act (TT a) (vac (Site L)) = vac (Site L) := (exists_im (oT L) (oT_inj L) (shift a)).choose_spec.2
omit hD in
lemma im_mul {g h : Site L → Site L} {U V : FOp L} (hU : Im (oT L) g U) (hV : Im (oT L) h V) : Im (oT L) (g ∘ h) (U * V) := by
  have u2 : (U * V)ᴴ * (U * V) = 1 := by
    rw [conjTranspose_mul]
    calc _ = Vᴴ * (Uᴴ * U) * V := by simp only [mul_assoc]
      _ = 1 := by rw [hU.u2, mul_one, hV.u2]
  refine ⟨mul_eq_one_comm.mp u2, u2, fun x m => ?_⟩
  rw [conjTranspose_mul]
  calc _ = U * (V * cOp (oT L) x m * Vᴴ) * Uᴴ := by simp only [mul_assoc]
    _ = _ := by rw [hV.c, hU.c]; rfl
omit hD in
lemma TT_comm (a b : Site L) : TT a * TT b = TT b * TT a := by
  refine im_unique (o := oT L) (g := shift a ∘ shift b) (im_mul (TT_im a) (TT_im b)) ?_ ?_ ?_
  · have := im_mul (TT_im b) (TT_im a)
    have e : (shift b ∘ shift a : Site L → Site L) = shift a ∘ shift b := by
      funext x; show x + a + b = x + b + a; abel
    rwa [e] at this
  · rw [act_mul, TT_vac, TT_vac]
  · rw [act_mul, TT_vac, TT_vac]
omit hD in
/-- translations and their adjoints -/
def TF (L : ℕ) [NeZero L] : Set (FOp L) := {A | ∃ a, A = TT a ∨ A = (TT a)ᴴ}
omit hD in
lemma TF_cf : CF (TF L) := by
  have h1 : ∀ a b : Site L, TT a * (TT b)ᴴ = (TT b)ᴴ * TT a := by
    intro a b
    calc _ = ((TT b)ᴴ * TT b) * TT a * (TT b)ᴴ := by rw [(TT_im b).u2, one_mul]
      _ = (TT b)ᴴ * (TT b * TT a) * (TT b)ᴴ := by simp only [mul_assoc]
      _ = (TT b)ᴴ * TT a * (TT b * (TT b)ᴴ) := by rw [TT_comm b a]; simp only [mul_assoc]
      _ = _ := by rw [(TT_im b).u1, mul_one]
  constructor
  · rintro _ ⟨a, rfl | rfl⟩ _ ⟨b, rfl | rfl⟩
    · exact TT_comm a b
    · exact h1 a b
    · exact (h1 b a).symm
    · rw [← conjTranspose_mul, ← conjTranspose_mul, TT_comm]
  · rintro _ ⟨a, rfl | rfl⟩
    · exact ⟨a, Or.inr rfl⟩
    · exact ⟨a, Or.inl (conjTranspose_conjTranspose _)⟩
omit hD in
lemma mom_of {v : Vec (Fock L)} (h1 : ‖v‖ = 1) (h : JE (TF L) v) : IsMom L v := by
  refine ⟨h1, fun a U hU => ?_⟩
  have : U = TT a := im_unique (Implements.im hU) (TT_im a) hU.2.2 (TT_vac a)
  rw [this]; exact h _ ⟨a, Or.inl rfl⟩
/-- "`𝒢` has an orthonormal basis of momentum vectors" (I.0), and `ρ̃` is the average over it -/
theorem mom_basis (hL : Even L) (ε μ : ℝ) {ρ : FOp L} (h : IsRhoT D L ε μ ρ) :
    ∃ (d : ℕ) (χ : Fin d → Vec (Fock L)), 0 < d ∧ Orthonormal ℂ χ ∧ (∀ i, χ i ∈ GG D L ε μ ∧ IsMom L (χ i)) ∧
      ρ = ((d:ℂ)⁻¹) • ∑ i, vst (χ i) := by
  obtain ⟨d, χ, hd, ho, hχ, hp⟩ := exists_low hL (Hmu_herm D L ε μ) (Hmu_cons hD L ε μ) (TF_cf (L := L)) (by
    rintro _ ⟨a, rfl | rfl⟩
    · exact (low_inv (TT_im a) (cov_Hmu hD (shift_aut a) (TT_im a) ε μ)).1
    · exact (low_inv (TT_im a) (cov_Hmu hD (shift_aut a) (TT_im a) ε μ)).2)
  exact ⟨d, χ, hd, ho, fun i => ⟨mem_low.mp (hχ i).1, mom_of (ho.1 i) (hχ i).2⟩, normProj_unique h hp⟩
end Tr

#print axioms exists_rhoL
#print axioms hcov_proof
#print axioms mom_basis
end FH.HR

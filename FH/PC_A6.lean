/-
FH.PC_A6: **Lemma A.6, (A19), for the letters of A.5: `FH.PB.A6S` is proved** (`A6S_of`). In the site basis the property `L19 X R` ("the entries of `R` are (A19) times the entries on `X`; `R` does not change the labels off `X`") holds for one-electron operators of both layers
(for layer 2 with the parity of layer 1, which cancels in pairs) and is kept by sums, products, adjoints and by enlarging `X`. No evenness is needed for that. No axioms, no `sorry`.
-/
import FH.PB_A7
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FH.PC
open FH.PB (k1_mul k2_mul k12 sitL sitL_ap)
local notation "ζ" => AR.sg
lemma z_add (a c : ZMod 2) : ζ (a + c) = ζ a * ζ c := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl <;> rcases h c with rfl | rfl <;> simp [AR.sg, show (1:ZMod 2) + 1 = 0 by decide]
lemma z_sq (a : ZMod 2) : ζ a * ζ a = 1 := by rw [← z_add, CharTwo.add_self_eq_zero]; simp [AR.sg]
lemma z_0 : ζ 0 = 1 := by simp [AR.sg]
lemma z_star (a : ZMod 2) : star (ζ a) = ζ a := by unfold AR.sg; split_ifs <;> simp
lemma z_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) : ζ (∑ i ∈ s, f i) = ∏ i ∈ s, ζ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z_0]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, z_add, ih]
lemma z_nat (n : ℕ) : ζ (n : ZMod 2) = (-1) ^ n := by
  rcases Nat.even_or_odd n with h | h
  · rw [(ZMod.natCast_eq_zero_iff_even).2 h, z_0, h.neg_one_pow]
  · rw [(ZMod.natCast_eq_one_iff_odd).2 h, h.neg_one_pow]; simp [AR.sg]
/-! ## the property -/
section L
variable {V Λ : Type} [Fintype V] [DecidableEq V] [Fintype Λ] [DecidableEq Λ] (o : V → ℕ) (π : Λ → ZMod 2) (e₀ : Λ)
def on (X : Finset V) (α : V → Λ) : V → Λ := fun x => if x ∈ X then α x else e₀
def sm (X : Finset V) (β α : V → Λ) : ZMod 2 := ∑ x ∈ X, (π (β x) + π (α x)) * ∑ y ∈ Finset.univ.filter (fun y => y ∉ X ∧ o y < o x), π (α y)
def EO (X : Finset V) (β α : V → Λ) : Prop := ∀ x, x ∉ X → β x = α x
instance (X : Finset V) (β α : V → Λ) : Decidable (EO X β α) := by unfold EO; infer_instance
def L19 (X : Finset V) (R : Matrix (V → Λ) (V → Λ) ℂ) : Prop := ∀ β α, R β α = if EO X β α then ζ (sm o π X β α) * R (on e₀ X β) (on e₀ X α) else 0
variable {o π e₀} {X Y : Finset V} {R T : Matrix (V → Λ) (V → Λ) ℂ}
lemma EO_on (β α : V → Λ) : EO X (on e₀ X β) (on e₀ X α) := fun x hx => by unfold on; rw [if_neg hx, if_neg hx]
lemma EO.symm {β α : V → Λ} (h : EO X β α) : EO X α β := fun x hx => (h x hx).symm
lemma EO.trans {β γ α : V → Λ} (h : EO X β γ) (h' : EO X γ α) : EO X β α := fun x hx => (h x hx).trans (h' x hx)
lemma L19.zero_of (h : L19 o π e₀ X R) {β α : V → Λ} (hn : ¬ EO X β α) : R β α = 0 := by rw [h, if_neg hn]
lemma L19.eq (h : L19 o π e₀ X R) {β α : V → Λ} (hn : EO X β α) : R β α = ζ (sm o π X β α) * R (on e₀ X β) (on e₀ X α) := by rw [h β α, if_pos hn]
lemma L19.add (h : L19 o π e₀ X R) (h' : L19 o π e₀ X T) : L19 o π e₀ X (R + T) := fun β α => by
  rw [Matrix.add_apply, Matrix.add_apply, h β α, h' β α]; split_ifs <;> ring
lemma L19.smul (c : ℂ) (h : L19 o π e₀ X R) : L19 o π e₀ X (c • R) := fun β α => by
  rw [Matrix.smul_apply, Matrix.smul_apply, h β α]; split_ifs <;> simp only [smul_eq_mul] <;> ring
lemma sm_self (β : V → Λ) : sm o π X β β = 0 := by unfold sm; simp [CharTwo.add_self_eq_zero]
lemma sm_comm {β α : V → Λ} (h : EO X β α) : sm o π X α β = sm o π X β α := by
  unfold sm; refine Finset.sum_congr rfl fun x _ => ?_
  rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun y hy => by rw [h y (Finset.mem_filter.1 hy).2.1]
lemma sm_add {β γ α : V → Λ} (h : EO X γ α) : sm o π X β γ + sm o π X γ α = sm o π X β α := by
  unfold sm; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_congr rfl fun y hy => by rw [h y (Finset.mem_filter.1 hy).2.1], ← add_mul]; congr 1
  calc _ = π (β x) + π (α x) + (π (γ x) + π (γ x)) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]
lemma L19.one : L19 o π e₀ X (1 : Matrix (V → Λ) (V → Λ) ℂ) := fun β α => by
  by_cases h : β = α
  · subst h; rw [if_pos (show EO X β β from fun _ _ => rfl), sm_self, z_0, one_apply_eq, one_apply_eq, one_mul]
  · rw [one_apply_ne h]; split_ifs with k
    · rw [one_apply_ne, mul_zero]
      intro e; apply h; funext x
      by_cases hx : x ∈ X
      · have := congrFun e x; unfold on at this; rwa [if_pos hx, if_pos hx] at this
      · exact k x hx
    · rfl
lemma L19.star (h : L19 o π e₀ X R) : L19 o π e₀ X Rᴴ := fun β α => by
  rw [conjTranspose_apply, conjTranspose_apply, h α β]
  by_cases k : EO X β α
  · rw [if_pos k, if_pos k.symm, star_mul', z_star, sm_comm k]
  · rw [if_neg k, if_neg fun q => k q.symm, star_zero]
lemma L19.mul (h : L19 o π e₀ X R) (h' : L19 o π e₀ X T) : L19 o π e₀ X (R * T) := fun β α => by
  rw [mul_apply, mul_apply]
  split_ifs with k
  · rw [← Finset.sum_filter_of_ne (p := fun γ => EO X γ α) (fun γ _ hn => by by_contra c; exact hn (by rw [h'.zero_of c, mul_zero])), Finset.mul_sum,
      ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun γ => EO X γ (on e₀ X α)) (fun γ _ hn => by by_contra c; exact hn (by rw [h'.zero_of c, mul_zero, mul_zero]))]
    refine Finset.sum_nbij' (fun γ => on e₀ X γ) (fun δ x => if x ∈ X then δ x else α x) ?_ ?_ ?_ ?_ ?_
    · intro γ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, EO_on _ _⟩
    · intro δ _; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x hx => if_neg hx⟩
    · intro γ hγ; funext x; by_cases hx : x ∈ X
      · simp [on, hx]
      · simp [hx, (Finset.mem_filter.1 hγ).2 x hx]
    · intro δ hδ; funext x; by_cases hx : x ∈ X
      · simp [on, hx]
      · have := (Finset.mem_filter.1 hδ).2 x hx; simp [on, hx] at this ⊢; exact this.symm
    · intro γ hγ
      have g := (Finset.mem_filter.1 hγ).2
      rw [h.eq (k.trans g.symm), h'.eq g, ← sm_add (β := β) g, z_add]; ring
  · refine Finset.sum_eq_zero fun γ _ => ?_
    by_cases a : EO X β γ
    · rw [h'.zero_of fun c => k (a.trans c), mul_zero]
    · rw [h.zero_of a, zero_mul]
lemma L19.mono (h0 : π e₀ = 0) (h : L19 o π e₀ X R) (hs : X ⊆ Y) : L19 o π e₀ Y R := fun β α => by
  have oo : ∀ γ : V → Λ, on e₀ X (on e₀ Y γ) = on e₀ X γ := fun γ => by
    funext x; unfold on; by_cases hx : x ∈ X
    · rw [if_pos hx, if_pos hx, if_pos (hs hx)]
    · rw [if_neg hx, if_neg hx]
  by_cases k : EO X β α
  · rw [if_pos (show EO Y β α from fun x hx => k x fun c => hx (hs c))]
    have k' : EO X (on e₀ Y β) (on e₀ Y α) := fun x hx => by unfold on; rw [k x hx]
    rw [h.eq k, h.eq k', oo, oo, ← mul_assoc, ← z_add]; congr 2
    have e : ∀ x ∈ X, (∑ y ∈ Finset.univ.filter (fun y => y ∉ X ∧ o y < o x), π (α y)) = (∑ y ∈ Finset.univ.filter (fun y => y ∉ Y ∧ o y < o x), π (α y)) + ∑ y ∈ Finset.univ.filter (fun y => y ∉ X ∧ o y < o x), π (on e₀ Y α y) := fun x _ => by
      simp only [Finset.sum_filter]; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun y _ => ?_
      by_cases a : y ∈ Y <;> by_cases c : o y < o x <;> by_cases f : y ∈ X <;> simp [on, a, c, f, h0]
      exact absurd (hs f) a
    have r1 : sm o π Y β α = ∑ x ∈ X, (π (β x) + π (α x)) * ∑ y ∈ Finset.univ.filter (fun y => y ∉ Y ∧ o y < o x), π (α y) := by
      unfold sm; symm; refine Finset.sum_subset hs fun x _ hx => ?_
      rw [k x hx, CharTwo.add_self_eq_zero, zero_mul]
    rw [r1]; unfold sm; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun x hx => ?_
    rw [e x hx, mul_add]; congr 2
    simp only [on, if_pos (hs hx)]
  · rw [h.zero_of k]
    split_ifs with c
    · rw [h.zero_of, mul_zero]
      intro q; apply k; intro x hx
      by_cases hy : x ∈ Y
      · have := q x hx; unfold on at this; rwa [if_pos hy, if_pos hy] at this
      · exact c x hy
    · rfl
/-- one-site operators with a string -/
lemma L19.base (h0 : π e₀ = 0) {x : V} {t : Λ → Λ → ℂ} (ht : ∀ i j, t i j ≠ 0 → π i + π j = 1)
    (hR : ∀ β α, R β α = if EO {x} β α then ζ (∑ y ∈ Finset.univ.filter (fun y => o y < o x), π (α y)) * t (β x) (α x) else 0) : L19 o π e₀ {x} R := fun β α => by
  rw [hR β α]; split_ifs with k
  · rw [hR, if_pos (EO_on _ _)]
    have a : ∀ γ : V → Λ, on e₀ {x} γ x = γ x := fun γ => by simp [on]
    have z : ∑ y ∈ Finset.univ.filter (fun y => o y < o x), π (on e₀ {x} α y) = 0 := by
      refine Finset.sum_eq_zero fun y hy => ?_
      have : y ≠ x := fun e => by have := (Finset.mem_filter.1 hy).2; rw [e] at this; exact lt_irrefl _ this
      simp [on, this, h0]
    rw [a, a, z, z_0, one_mul]
    by_cases c : t (β x) (α x) = 0
    · rw [c]; ring
    · congr 2; unfold sm; rw [Finset.sum_singleton, ht _ _ c, one_mul]; congr 1; ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun q => ⟨fun e => by rw [e] at q; exact lt_irrefl _ q, q⟩, fun q => q.2⟩
  · rfl
end L

/-! ## operators in the site basis -/
section S
variable {D : Local} (b : SBas D) (s : FHG.Shape)
lemma par_nz (i : b.Λ) (p : Loc × Loc) (h : b.u i p ≠ 0) : b.par i = ((pL p.1 + pL p.2 : ℕ) : ZMod 2) := by
  have h1 := b.hnu i p h; have h2 := b.hnd i p h
  have e : b.nu' i + b.nd' i = ((pL p.1 + pL p.2 : ℕ) : ℤ) + 2 * (-2) := by rw [FH.PB.nocc_eq, FH.PB.nocc_eq]; push_cast; linarith
  unfold SBas.par; rw [e]; push_cast; rw [show (-4 : ZMod 2) = 0 by decide, add_zero]
/-- product operators in the site basis -/
lemma sit_prod (B : M2 s) (f : s.V → Loc × Loc → Loc × Loc → ℂ) (h : ∀ q p : (s.V → Loc) × (s.V → Loc), PA.Ks s q * B q p * PA.Ks s p = ∏ y, f y (q.1 y, q.2 y) (p.1 y, p.2 y)) (β α : s.V → b.Λ) :
    sit b s B β α = ∏ y, ∑ c : Loc × Loc, ∑ a : Loc × Loc, star (b.u (β y) a) * f y a c * b.u (α y) c := by
  let κ := Equiv.arrowProdEquivProdArrow s.V (fun _ => Loc) (fun _ => Loc)
  rw [Fintype.prod_sum]; simp only [Fintype.prod_sum]
  unfold sit; rw [mul_apply, ← κ.sum_comp]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [mul_apply, ← κ.sum_comp, Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [conjTranspose_apply]; unfold Um; rw [star_star, star_mul', Ks_star, star_prod]
  have := h (κ q) (κ p)
  calc _ = (PA.Ks s (κ q) * B (κ q) (κ p) * PA.Ks s (κ p)) * ((∏ y, star (b.u (β y) ((κ q).1 y, (κ q).2 y))) * ∏ y, b.u (α y) ((κ p).1 y, (κ p).2 y)) := by ring
    _ = _ := by rw [this, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun y _ => ?_; show f y (q y) (p y) * (star (b.u (β y) (q y)) * b.u (α y) (p y)) = _; ring
lemma par_lab (hD : D.Good) (a : Letter) : b.par (b.lab a) = 0 := by
  obtain ⟨p, hp⟩ : ∃ p, b.u (b.lab a) p ≠ 0 := by by_contra h; push_neg at h; have := b.ortho (b.lab a) (b.lab a); simp [h] at this
  rw [par_nz b _ p hp]; unfold pL
  have z : ∀ v w : Loc → ℝ, ((v p.1 : ℂ) * w p.2 ≠ 0) → v p.1 ≠ 0 ∧ w p.2 ≠ 0 := fun v w h => ⟨fun c => h (by simp [c]), fun c => h (by simp [c])⟩
  have t22 : (D.v2 p.1 : ℂ) * D.v2 p.2 ≠ 0 → nocc p.1 + nocc p.2 = 4 := fun h => by rw [nocc2 hD (z _ _ h).1, nocc2 hD (z _ _ h).2]
  have t44 : (D.v4 p.1 : ℂ) * D.v4 p.2 ≠ 0 → nocc p.1 + nocc p.2 = 8 := fun h => by rw [nocc4 hD (z _ _ h).1, nocc4 hD (z _ _ h).2]
  have t42 : (D.v4 p.1 : ℂ) * D.v2 p.2 ≠ 0 → nocc p.1 + nocc p.2 = 6 := fun h => by rw [nocc4 hD (z _ _ h).1, nocc2 hD (z _ _ h).2]
  have t24 : (D.v2 p.1 : ℂ) * D.v4 p.2 ≠ 0 → nocc p.1 + nocc p.2 = 6 := fun h => by rw [nocc2 hD (z _ _ h).1, nocc4 hD (z _ _ h).2]
  have g : nocc p.1 + nocc p.2 = 4 ∨ nocc p.1 + nocc p.2 = 8 ∨ nocc p.1 + nocc p.2 = 6 := by
    cases a
    · rw [b.he] at hp; exact .inl (t22 hp)
    · rw [b.hd] at hp; exact .inr (.inl (t44 hp))
    · rw [b.hc] at hp; by_contra c; push_neg at c
      apply hp; rw [not_not.1 fun h => c.2.2 (t42 h), not_not.1 fun h => c.2.2 (t24 h)]; simp
    · rw [b.hs] at hp; by_contra c; push_neg at c
      apply hp; rw [not_not.1 fun h => c.2.2 (t42 h), not_not.1 fun h => c.2.2 (t24 h)]; simp
  rcases g with g | g | g <;> rw [g] <;> decide
/-- a one-site odd operator with a string -/
lemma sit_base (hD : D.Good) (B : M2 s) (x : s.V) (o1 : Loc × Loc → Loc × Loc → ℂ) (ho : ∀ a c, o1 a c ≠ 0 → (pL a.1 + pL a.2) % 2 ≠ (pL c.1 + pL c.2) % 2)
    (h : ∀ q p : (s.V → Loc) × (s.V → Loc), PA.Ks s q * B q p * PA.Ks s p = ∏ y, if y = x then o1 (q.1 y, q.2 y) (p.1 y, p.2 y) else if (q.1 y, q.2 y) = (p.1 y, p.2 y) then (if ord s y < ord s x then (-1) ^ (pL (p.1 y) + pL (p.2 y)) else 1) else 0) :
    L19 (ord s) b.par (b.lab .e) {x} (sit b s B) := by
  have pe : b.par (b.lab .e) = 0 := par_lab b hD _
  refine L19.base pe (t := fun i j => ∑ c : Loc × Loc, ∑ a : Loc × Loc, star (b.u i a) * o1 a c * b.u j c) (fun i j hn => ?_) fun β α => ?_
  · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    have h2 := right_ne_zero_of_mul ha; have h3 := left_ne_zero_of_mul ha
    have h4 := star_ne_zero.1 (left_ne_zero_of_mul h3); have h5 := ho _ _ (right_ne_zero_of_mul h3)
    rw [par_nz b i a h4, par_nz b j c h2, ← Nat.cast_add, ZMod.natCast_eq_one_iff_odd, Nat.odd_iff]; omega
  · rw [sit_prod b s B (fun y a c => if y = x then o1 a c else if a = c then (if ord s y < ord s x then (-1) ^ (pL c.1 + pL c.2) else 1) else 0) (fun q p => h q p)]
    have k : ∀ y, y ≠ x → (∑ c : Loc × Loc, ∑ a : Loc × Loc, star (b.u (β y) a) * (if y = x then o1 a c else if a = c then (if ord s y < ord s x then (-1) ^ (pL c.1 + pL c.2) else 1) else 0) * b.u (α y) c) =
        if β y = α y then (if ord s y < ord s x then ζ (b.par (α y)) else 1) else 0 := fun y hy => by
      simp only [if_neg hy, mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      have e : ∀ c : Loc × Loc, (if ord s y < ord s x then star (b.u (β y) c) * (-1) ^ (pL c.1 + pL c.2) * b.u (α y) c else star (b.u (β y) c) * 1 * b.u (α y) c) = (if ord s y < ord s x then ζ (b.par (α y)) else 1) * (star (b.u (β y) c) * b.u (α y) c) := fun c => by
        by_cases z : b.u (α y) c = 0
        · rw [z]; simp
        · rw [par_nz b _ c z, z_nat]; split_ifs <;> ring
      rw [Finset.sum_congr rfl fun c _ => e c, ← Finset.mul_sum, b.ortho]; split_ifs <;> simp
    split_ifs with g
    · have e1 : ζ (∑ y ∈ Finset.univ.filter (fun y => ord s y < ord s x), b.par (α y)) = ∏ y ∈ Finset.univ.erase x, if ord s y < ord s x then ζ (b.par (α y)) else 1 := by
        rw [z_sum, Finset.prod_filter]; symm
        refine Finset.prod_subset (Finset.erase_subset _ _) fun y _ hy => ?_
        have : y = x := by by_contra c; exact hy (Finset.mem_erase.2 ⟨c, Finset.mem_univ _⟩)
        rw [this, if_neg (lt_irrefl _)]
      rw [e1, ← Finset.prod_erase_mul _ _ (Finset.mem_univ x)]
      refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun y hy => ?_) ?_
      · have hy := Finset.ne_of_mem_erase hy
        rw [k y hy, if_pos (g y (by simpa using hy))]
      · simp only [if_true]
    · unfold EO at g; push_neg at g; obtain ⟨y, hy, hn⟩ := g
      have hy : y ≠ x := by simpa using hy
      exact Finset.prod_eq_zero (Finset.mem_univ y) (by rw [k y hy, if_neg hn])
/-! ### the two kinds of one-electron operators -/
lemma m1p (a c : ℕ) (h : (a + c) % 2 = 1) (n : ℕ) : ((-1:ℂ)) ^ (a * n) * (-1) ^ (c * n) = (-1) ^ n := by
  rw [← pow_add, ← add_mul]; obtain ⟨k, hk⟩ := Nat.odd_iff.2 h
  rw [hk, add_mul, one_mul, pow_add, mul_assoc, pow_mul]; simp
lemma m1q (a c : ℕ) (h : (a + c) % 2 = 1) (n : ℕ) : ((-1:ℂ)) ^ (n * a) * (-1) ^ (n * c) = (-1) ^ n := by rw [mul_comm n, mul_comm n]; exact m1p a c h n
lemma m1s (n : ℕ) : ((-1:ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
lemma cl_par {m : LMode} {a c : Loc} (h : cLoc m a c ≠ 0) : (pL a + pL c) % 2 = 1 := by unfold pL; rw [cl_n h]; omega
/-- parity of layer 1 -/
def Z1 : M1 s := diagonal fun p => ∏ y, (-1) ^ pL (p y)
lemma Z1_sq : Z1 s * Z1 s = 1 := by
  unfold Z1; rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext p; rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun y _ => m1s _
/-- layer 1 -/
lemma K_l1 (x : s.V) (m : LMode) (q p : (s.V → Loc) × (s.V → Loc)) : PA.Ks s q * l1 (cOp (ord s) x m) q p * PA.Ks s p =
    ∏ y, if y = x then (if (q.2 y) = (p.2 y) then (-1) ^ pL (p.2 y) * cLoc m (q.1 y) (p.1 y) * (-1) ^ pL (p.2 y) else 0) else if (q.1 y, q.2 y) = (p.1 y, p.2 y) then (if ord s y < ord s x then (-1) ^ (pL (p.1 y) + pL (p.2 y)) else 1) else 0 := by
  obtain ⟨q1, q2⟩ := q; obtain ⟨p1, p2⟩ := p; dsimp only
  have L : l1 (cOp (ord s) x m) (q1, q2) (p1, p2) = (∏ y, if ord s y < ord s x then sgn (nocc (q1 y)) else 1) * (if ∀ y, y ≠ x → q1 y = p1 y then cLoc m (q1 x) (p1 x) else 0) * if q2 = p2 then 1 else 0 := by
    unfold l1 cOp; rw [kroneckerMap_apply, diagonal_mul, emb_ap, one_apply]
  rw [L]
  by_cases h2 : q2 = p2
  swap
  · obtain ⟨z, hz⟩ : ∃ z, q2 z ≠ p2 z := by by_contra c; push_neg at c; exact h2 (funext c)
    rw [if_neg h2]; simp only [mul_zero, zero_mul]; symm; refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    by_cases e : z = x
    · rw [if_pos e, if_neg hz]
    · rw [if_neg e, if_neg (by simp [hz])]
  subst h2
  by_cases h1 : ∀ y, y ≠ x → q1 y = p1 y
  swap
  · rw [if_neg h1]; push_neg at h1; obtain ⟨z, e, hz⟩ := h1
    simp only [mul_zero, zero_mul]; symm; refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    rw [if_neg e, if_neg (by simp [hz])]
  rw [if_pos h1, if_pos rfl]
  by_cases h0 : cLoc m (q1 x) (p1 x) = 0
  · rw [h0]; simp only [mul_zero, zero_mul]; symm; exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [h0])
  have hp := cl_par h0
  have KK : PA.Ks s (q1, q2) * PA.Ks s (p1, q2) = ∏ y, if ord s y < ord s x then (-1) ^ pL (q2 y) else 1 := by
    unfold PA.Ks; rw [← Finset.prod_mul_distrib, Finset.prod_eq_single x]
    · rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun y _ => ?_
      split_ifs
      · exact m1p _ _ hp _
      · norm_num
    · intro z _ hz; rw [← Finset.prod_mul_distrib]; refine Finset.prod_eq_one fun y _ => ?_
      dsimp only; rw [h1 z hz]; split_ifs
      · exact m1s _
      · norm_num
    · intro h; exact absurd (Finset.mem_univ _) h
  calc _ = (PA.Ks s (q1, q2) * PA.Ks s (p1, q2)) * (∏ y, if ord s y < ord s x then sgn (nocc (q1 y)) else 1) * ∏ y, (if y = x then cLoc m (q1 x) (p1 x) else 1) := by
        rw [Finset.prod_ite_eq' Finset.univ x, if_pos (Finset.mem_univ _)]; ring
    _ = _ := by
        rw [KK, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun y _ => ?_
        by_cases e : y = x
        · subst e; simp only [if_true, lt_irrefl, if_false]; linear_combination (-cLoc m (q1 y) (p1 y)) * m1s (pL (q2 y))
        · rw [if_neg e, if_neg e, h1 y e, if_pos rfl]; unfold sgn pL; split_ifs
          · rw [pow_add]; ring
          · norm_num
/-- layer 2 with the parity of layer 1 -/
lemma K_l2 (x : s.V) (m : LMode) (q p : (s.V → Loc) × (s.V → Loc)) : PA.Ks s q * (l2 (cOp (ord s) x m) * l1 (Z1 s)) q p * PA.Ks s p =
    ∏ y, if y = x then (if (q.1 y) = (p.1 y) then (-1) ^ pL (p.1 y) * cLoc m (q.2 y) (p.2 y) else 0) else if (q.1 y, q.2 y) = (p.1 y, p.2 y) then (if ord s y < ord s x then (-1) ^ (pL (p.1 y) + pL (p.2 y)) else 1) else 0 := by
  obtain ⟨q1, q2⟩ := q; obtain ⟨p1, p2⟩ := p; dsimp only
  have L : (l2 (cOp (ord s) x m) * l1 (Z1 s)) (q1, q2) (p1, p2) = (∏ y, if ord s y < ord s x then sgn (nocc (q2 y)) else 1) * (if ∀ y, y ≠ x → q2 y = p2 y then cLoc m (q2 x) (p2 x) else 0) * if q1 = p1 then ∏ y, (-1) ^ pL (p1 y) else 0 := by
    unfold l2 l1 cOp Z1; rw [← mul_kronecker_mul, kroneckerMap_apply, one_mul, mul_one, diagonal_mul, emb_ap, diagonal_apply, mul_comm]
    congr 1; split_ifs with h
    · rw [h]
    · rfl
  rw [L]
  by_cases h2 : q1 = p1
  swap
  · obtain ⟨z, hz⟩ : ∃ z, q1 z ≠ p1 z := by by_contra c; push_neg at c; exact h2 (funext c)
    rw [if_neg h2]; simp only [mul_zero, zero_mul]; symm; refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    by_cases e : z = x
    · rw [if_pos e, if_neg hz]
    · rw [if_neg e, if_neg (by simp [hz])]
  subst h2
  by_cases h1 : ∀ y, y ≠ x → q2 y = p2 y
  swap
  · rw [if_neg h1]; push_neg at h1; obtain ⟨z, e, hz⟩ := h1
    simp only [mul_zero, zero_mul]; symm; refine Finset.prod_eq_zero (Finset.mem_univ z) ?_
    rw [if_neg e, if_neg (by simp [hz])]
  rw [if_pos h1, if_pos rfl]
  by_cases h0 : cLoc m (q2 x) (p2 x) = 0
  · rw [h0]; simp only [mul_zero, zero_mul]; symm; exact Finset.prod_eq_zero (Finset.mem_univ x) (by simp [h0])
  have hp := cl_par h0
  have KK : PA.Ks s (q1, q2) * PA.Ks s (q1, p2) = ∏ y, if ord s x < ord s y then (-1) ^ pL (q1 y) else 1 := by
    unfold PA.Ks; rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun z _ => ?_
    rw [← Finset.prod_mul_distrib, Finset.prod_eq_single x]
    · split_ifs
      · exact m1q _ _ hp _
      · norm_num
    · intro y _ hy; dsimp only; rw [h1 y hy]; split_ifs
      · exact m1s _
      · norm_num
    · intro h; exact absurd (Finset.mem_univ _) h
  calc _ = (PA.Ks s (q1, q2) * PA.Ks s (q1, p2)) * (∏ y, if ord s y < ord s x then sgn (nocc (q2 y)) else 1) * (∏ y, (-1) ^ pL (q1 y)) * ∏ y, (if y = x then cLoc m (q2 x) (p2 x) else 1) := by
        rw [Finset.prod_ite_eq' Finset.univ x, if_pos (Finset.mem_univ _)]; ring
    _ = _ := by
        rw [KK, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun y _ => ?_
        by_cases e : y = x
        · subst e; simp only [if_true, lt_irrefl, if_false]; ring
        · rw [if_neg e, if_neg e, h1 y e, if_pos rfl]; unfold sgn
          rcases lt_trichotomy (ord s y) (ord s x) with h | h | h
          · rw [if_pos h, if_pos h, if_neg h.not_gt, pow_add]; unfold pL; ring
          · exact absurd (ord_inj s h) e
          · rw [if_neg h.not_gt, if_neg h.not_gt, if_pos h]; linear_combination m1s (pL (q1 y))
/-! ### from the algebra -/
lemma sit_mul (A B : M2 s) : sit b s (A * B) = sit b s A * sit b s B := by
  have h : (Um b s)ᴴ * (Um b s * (B * (Um b s)ᴴ)) = B * (Um b s)ᴴ := by rw [← Matrix.mul_assoc, Um2 b s, Matrix.one_mul]
  unfold sit; simp only [Matrix.mul_assoc]; rw [h]
lemma sit_star (A : M2 s) : sit b s Aᴴ = (sit b s A)ᴴ := by unfold sit; rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
lemma sit_one : sit b s 1 = 1 := by unfold sit; rw [Matrix.mul_one, Um1]
def LS (X : Finset s.V) (A : M2 s) : Prop := L19 (ord s) b.par (b.lab .e) X (sit b s A)
variable {b s} {X Y : Finset s.V} {A B : M2 s}
lemma LS.one : LS b s X 1 := by unfold LS; rw [sit_one]; exact .one
lemma LS.mul (h : LS b s X A) (h' : LS b s X B) : LS b s X (A * B) := by unfold LS; rw [sit_mul]; exact L19.mul h h'
lemma LS.star (h : LS b s X A) : LS b s X Aᴴ := by unfold LS; rw [sit_star]; exact L19.star h
lemma LS.add (h : LS b s X A) (h' : LS b s X B) : LS b s X (A + B) := by unfold LS; rw [← sitL_ap, map_add]; exact L19.add h h'
lemma LS.smul (c : ℂ) (h : LS b s X A) : LS b s X (c • A) := by unfold LS; rw [← sitL_ap, map_smul]; exact L19.smul c h
lemma LS.neg (h : LS b s X A) : LS b s X (-A) := by have := h.smul (-1); rwa [neg_one_smul] at this
lemma LS.sub (h : LS b s X A) (h' : LS b s X B) : LS b s X (A - B) := by rw [sub_eq_add_neg]; exact h.add h'.neg
lemma LS.mono (hD : D.Good) (h : LS b s X A) (hs : X ⊆ Y) : LS b s Y A := L19.mono (par_lab b hD _) h hs
lemma l1_one' : l1 (1 : M1 s) = 1 := by unfold l1; exact one_kronecker_one
lemma l2_one' : l2 (1 : M1 s) = 1 := by unfold l2; exact one_kronecker_one
lemma l1_star' (A : M1 s) : l1 Aᴴ = (l1 A)ᴴ := by unfold l1; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l2_star' (A : M1 s) : l2 Aᴴ = (l2 A)ᴴ := by unfold l2; rw [conjTranspose_kronecker, conjTranspose_one]
lemma l1_smul' (c : ℂ) (A : M1 s) : l1 (c • A) = c • l1 A := by unfold l1; exact smul_kronecker _ _ _
lemma l2_smul' (c : ℂ) (A : M1 s) : l2 (c • A) = c • l2 A := by unfold l2; exact kronecker_smul _ _ _
lemma l1_add' (A B : M1 s) : l1 (A + B) = l1 A + l1 B := by unfold l1; exact add_kronecker _ _ _
lemma l2_add' (A B : M1 s) : l2 (A + B) = l2 A + l2 B := by unfold l2; exact kronecker_add _ _ _
def Zp (s : FHG.Shape) (k : Bool) : M2 s := if k then l1 (Z1 s) else 1
lemma Zp_c (k : Bool) (A : M1 s) : Zp s k * l2 A = l2 A * Zp s k := by
  unfold Zp; split_ifs
  · exact k12 _ _
  · rw [Matrix.one_mul, Matrix.mul_one]
lemma Zp_m (k l : Bool) : Zp s k * Zp s l = Zp s (xor k l) := by
  cases k <;> cases l <;> simp [Zp, ← k1_mul, Z1_sq, l1_one']
lemma Zp_s (k : Bool) : (Zp s k)ᴴ = Zp s k := by
  unfold Zp; split_ifs
  · rw [← l1_star']; congr 1; unfold Z1; rw [diagonal_conjTranspose]; congr 1; funext p; simp [star_prod]
  · simp
lemma LS.c1 (hD : D.Good) {x : s.V} (hx : x ∈ X) (m : LMode) : LS b s X (l1 (cOp (ord s) x m)) := by
  refine LS.mono hD (X := {x}) ?_ (by simpa using hx)
  refine sit_base b s hD _ x (fun a c => if a.2 = c.2 then (-1) ^ pL c.2 * cLoc m a.1 c.1 * (-1) ^ pL c.2 else 0) (fun a c h => ?_) (K_l1 s x m)
  dsimp only at h; split_ifs at h with e
  · have := cl_par (right_ne_zero_of_mul (left_ne_zero_of_mul h)); rw [e]; omega
  · exact absurd rfl h
lemma LS.c2 (hD : D.Good) {x : s.V} (hx : x ∈ X) (m : LMode) : LS b s X (l2 (cOp (ord s) x m) * l1 (Z1 s)) := by
  refine LS.mono hD (X := {x}) ?_ (by simpa using hx)
  refine sit_base b s hD _ x (fun a c => if a.1 = c.1 then (-1) ^ pL c.1 * cLoc m a.2 c.2 else 0) (fun a c h => ?_) (K_l2 s x m)
  dsimp only at h; split_ifs at h with e
  · have := cl_par (right_ne_zero_of_mul h); rw [e]; omega
  · exact absurd rfl h
theorem LS.al (hD : D.Good) {k : Bool} {A : M1 s} (h : Al (ord s) X k A) : LS b s X (l1 A) ∧ LS b s X (l2 A * Zp s k) := by
  induction h with
  | one => exact ⟨by rw [l1_one']; exact .one, by rw [l2_one']; simp only [Zp, Bool.false_eq_true, if_false, one_mul]; exact .one⟩
  | c h m => exact ⟨.c1 hD h m, .c2 hD h m⟩
  | star _ ih => exact ⟨by rw [l1_star']; exact ih.1.star, by have := ih.2.star; rwa [conjTranspose_mul, Zp_s, ← l2_star', Zp_c] at this⟩
  | mul _ _ a c => exact ⟨by rw [k1_mul]; exact a.1.mul c.1, by have := a.2.mul c.2; rwa [mul_assoc, ← mul_assoc (Zp s _), Zp_c, mul_assoc (l2 _) (Zp s _), Zp_m, ← mul_assoc, ← k2_mul] at this⟩
  | add _ _ a c => exact ⟨by rw [l1_add']; exact a.1.add c.1, by rw [l2_add', add_mul]; exact a.2.add c.2⟩
  | smul z _ a => exact ⟨by rw [l1_smul']; exact a.1.smul z, by rw [l2_smul', smul_mul_assoc]; exact a.2.smul z⟩
lemma LS.e1 (hD : D.Good) {A : M1 s} (h : Al (ord s) X false A) : LS b s X (l1 A) := (LS.al hD h).1
lemma LS.e2 (hD : D.Good) {A : M1 s} (h : Al (ord s) X false A) : LS b s X (l2 A) := by have := (LS.al (b := b) hD h).2; simpa [Zp] using this
lemma LS.tw (hD : D.Good) {A : M1 s} (h : Al (ord s) X false A) : LS b s X (tw2 s A) := by unfold tw2 two; exact (LS.e1 hD h).add (.e2 hD h)
/-! ### the letters -/
lemma bF_Al (hD : D.Good) {x : s.V} (hx : x ∈ X) : Al (ord s) X false (D.bF x : M1 s) := .emb (fun u v h => by
  have a := nocc2 hD (s := u) (by intro c; apply h; simp [kb, c]); have c := nocc4 hD (s := v) (by intro c; apply h; simp [kb, c])
  rw [a, c]) hx
lemma LS.ite {c : Prop} [Decidable c] (h : LS b s X A) : LS b s X (if c then A else 0) := by
  split_ifs
  · exact h
  · have := (LS.one (b := b) (s := s) (X := X)).smul 0; rwa [zero_smul] at this
lemma LS.ite' {c : Prop} [Decidable c] (h : LS b s X A) : LS b s X (if c then 0 else A) := by
  split_ifs
  · have := (LS.one (b := b) (s := s) (X := X)).smul 0; rwa [zero_smul] at this
  · exact h
lemma LS.PP (hD : D.Good) : LS b s X (PP D s X) := (LS.e1 hD (.PX hD)).mul (.e2 hD (.PX hD))
lemma LS.QQ (hD : D.Good) : LS b s X (QQ' D s X) := LS.one.sub (.PP hD)
lemma LS.Cxy (hD : D.Good) {x y : s.V} (hx : x ∈ X) (hy : y ∈ X) : LS b s X (Cxy D x y) :=
  ((LS.e1 hD (bF_Al hD hx)).star.mul (.e2 hD (bF_Al hD hy))).add ((LS.e2 hD (bF_Al hD hx)).star.mul (.e1 hD (bF_Al hD hy)))
lemma Al.QXQ (hD : D.Good) {A : M1 s} (h : Al (ord s) X false A) : Al (ord s) X false (D.QX X * A * D.QX X) := .mul' (.mul' (.QX hD) h) (.QX hD)
lemma nst_Al (hD : D.Good) (A : As s) (h : Al (ord s) A.1 false A.2) (l1 l2) : Al (ord s) (nst D s A l1 l2).1 false (nst D s A l1 l2).2 := by
  unfold nst
  have a : ∀ (l : List (At s)) (A : As s), Al (ord s) A.1 false A.2 → Al (ord s) (l.foldl (fun B a => FH.PA.br s (XA s a, SA D s a) B) A).1 false (l.foldl (fun B a => FH.PA.br s (XA s a, SA D s a) B) A).2 := fun l => by
    induction l with
    | nil => intro A h; exact h
    | cons a l ih => intro A h; exact ih _ (FH.PB.br_Al hD s (A := (XA s a, SA D s a)) (FH.PB.SA_Al hD s a) h).1
  have c : ∀ (l : List (At s × At s)) (A : As s), Al (ord s) A.1 false A.2 → Al (ord s) (l.foldl (fun B p => FH.PA.br s (S2h D s p) B) A).1 false (l.foldl (fun B p => FH.PA.br s (S2h D s p) B) A).2 := fun l => by
    induction l with
    | nil => intro A h; exact h
    | cons a l ih => intro A h; exact ih _ (FH.PB.br_Al hD s (A := S2h D s a) (FH.PB.S2h_Al hD s a) h).1
  exact c l2 _ (a l1 A h)
theorem LS.mat (hD : D.Good) (ε : ℝ) (hor : Bool) (l : Lt s) : LS b s (l.X D) (l.mat D ε hor) := by
  rcases l with a | p | e | p | p | p | p | p
  · exact .smul _ (.tw hD (Al.QXQ hD (FH.PB.Wh_Al s a)))
  · exact .smul _ (.tw hD (Al.QXQ hD (FH.PB.A2h_Al hD s p.1 p.2).1))
  · refine .smul _ (.tw hD (Al.QXQ hD (.add (.smul _ .one) (.smul _ (.add (.emb (ev_diag _) ?_) (.emb (ev_diag _) ?_)))))) <;> simp [Lt.X, Xe]
  · have h0 : Al (ord s) (Xe s p.1) false ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) := .mul' (.star (bF_Al hD (by simp [Xe]))) (bF_Al hD (by simp [Xe]))
    have h : Al (ord s) (Xe s p.1) false (if p.2 then ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1) : M1 s) else ((D.bF (bsn p.1))ᴴ * D.bF (bfs p.1))ᴴ) := by split_ifs; exacts [h0, h0.star]
    exact .smul _ (((LS.e1 hD h).mul (LS.one.sub (.e2 hD (.PX hD)))).add ((LS.e2 hD h).mul (LS.one.sub (.e1 hD (.PX hD)))))
  · show LS b s (Xe s p.1) (if p.1.1.2 = hor then _ else _)
    have c : LS b s (Xe s p.1) (FH.P.Cxy D (bsn p.1) (bfs p.1)) := .Cxy hD (by simp [Xe]) (by simp [Xe])
    split_ifs
    · exact ((LS.QQ hD).mul c).mul (.QQ hD)
    · exact ((LS.QQ hD).mul c.star.neg).mul (.QQ hD)
    · have := (LS.one (b := b) (s := s) (X := Xe s p.1)).smul 0; rwa [zero_smul] at this
  · have h0 : Al (ord s) {p.1} false (D.bF p.1 : M1 s) := bF_Al hD (by simp)
    refine ((LS.QQ hD).mul (.tw hD ?_)).mul (.QQ hD)
    split_ifs; exacts [h0.star, h0]
  · have h : Al (ord s) (ser1 D s p.1 p.2.1 p.2.2).1 false (ser1 D s p.1 p.2.1 p.2.2).2 := .smul _ (nst_Al hD _ (.sub (FH.PB.Wh_Al s _) (.smul _ (.offX hD (FH.PB.Wh_Al s _)))) _ _)
    exact LS.ite (.smul _ (.tw hD h))
  · have h : Al (ord s) (ser2 D s p.1 p.2).1 false (ser2 D s p.1 p.2).2 := .smul _ (nst_Al hD _ (.offX hD (FH.PB.A2h_Al hD s _ _).1) _ _)
    exact LS.ite' (.smul _ (.tw hD h))
end S
/-- **Lemma A.6, (A19), for every letter of A.5** -/
theorem A6S_of {D : Local} (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d] : FH.PB.A6S b ε hor d := by
  intro l β α
  have h := LS.mat (b := b) (s := FHG.tor d) hD ε hor l β α
  have pp : ∀ i, (Ysy b ε hor d).par i = b.par i := fun i => by
    show (if b.succ i then 0 else b.par i) = _
    split_ifs with c
    · unfold SBas.succ at c; obtain ⟨a, rfl⟩ := of_decide_eq_true c; exact (par_lab b hD a).symm
    · rfl
  have e : FH.PB.sig19 b ε hor d (l.X D) β α = sm (ord (FHG.tor d)) b.par (l.X D) β α := by
    unfold FH.PB.sig19 sm; simp only [pp]; refine Finset.sum_congr rfl fun x _ => ?_
    congr 1; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact Iff.rfl
  have o1 : ∀ γ : Sl d → b.Λ, FH.PB.onX b d (l.X D) γ = on (b.lab .e) (l.X D) γ := fun γ => by
    funext x; unfold FH.PB.onX on; by_cases c : x ∈ l.X D
    · rw [if_pos c, if_pos c]
    · rw [if_neg c, if_neg c]
  rw [e, o1, o1]
  generalize l.mat D ε hor = M at *
  by_cases c : EO (l.X D) β α
  · rw [if_pos c] at h; rw [if_pos (show ∀ x, x ∉ l.X D → β x = α x from c)]; exact h
  · rw [if_neg c] at h; rw [if_neg (show ¬ ∀ x, x ∉ l.X D → β x = α x from c)]; exact h
end FH.PC
#print axioms FH.PC.A6S_of

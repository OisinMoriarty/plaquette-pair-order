/-
FH.P_Fold: **the generator of the definite trace against the weights of `ZT`.** In the folded basis (A15) the doubled pure generator with tilt `θ`, skew field `s` and pins is, entry by entry, the generator
of the free expansion behind `FHG.ZT`: `amplitude/τ · e^{θ·disp} · (1 + s·skw)` for the moves (`edge_letters`), `√2 g` for the pins (`pin_letters`), the count `n_x` for the slope (`cnt_letters`).
This fixes, in Lean, the amplitudes `τ/2` and `√2 g τ`, the direction of the tilt, and the sign and the factor 2 of the skew field. NOT proved in Lean (checked numerically): that `ZT` at zero potential is the
trace of the exponential of this generator (Dyson expansion), and that the electron generator tends to the pure one as `ε → 0`. No axioms, no `sorry`.
-/
import FH.HX_TN
import FH.G_Torus

open Matrix
open scoped ComplexConjugate Kronecker
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
namespace FH.P
open FH.HI FH.HR FH.HX FH.HX.Pm
variable {L : ℕ} [NeZero L]
/-- letters of the folded basis (A15) -/
def lt : V4 → Letter | (false, false) => .e | (true, true) => .d | (true, false) => .c | (false, true) => .s
/-- off the sites `x, y` nothing changes -/
def off2 (x y : HI.Site L) (s t : T4 L) : Prop := ∀ z, z ≠ x → z ≠ y → s z = t z
open Classical in
lemma emb2 {x y : HI.Site L} (h : x ≠ y) (A B : Matrix V4 V4 ℂ) (s t : T4 L) : ((emb x A : Matrix (T4 L) (T4 L) ℂ) * emb y B) s t = if off2 x y s t then A (s x) (t x) * B (s y) (t y) else 0 := by
  rw [mul_apply, Finset.sum_eq_single (Function.update s x (t x))]
  · rw [emb_ap, emb_ap, if_pos fun z hz => (Function.update_of_ne hz _ _).symm, Function.update_self]
    by_cases k : off2 x y s t
    · rw [if_pos k, if_pos, Function.update_of_ne h.symm]
      intro z hz; by_cases hx : z = x
      · rw [hx, Function.update_self]
      · rw [Function.update_of_ne hx]; exact k z hx hz
    · rw [if_neg k, if_neg, mul_zero]
      intro k'; apply k; intro z hx hy; rw [← k' z hy, Function.update_of_ne hx]
  · intro u _ hu
    rw [emb_ap, emb_ap]
    by_cases h1 : ∀ z, z ≠ x → s z = u z
    · rw [if_pos h1, if_neg, mul_zero]
      intro h2; apply hu; funext z; by_cases hz : z = x
      · rw [hz, Function.update_self]; exact h2 x h
      · rw [Function.update_of_ne hz]; exact (h1 z hz).symm
    · rw [if_neg h1, zero_mul]
  · intro h'; exact absurd (Finset.mem_univ _) h'
/-- one bond of the doubled pure generator (minus the Hamiltonian): hop `y → x`, `x = y + e_j`, tilt `θ`, skew field `s` -/
def bondG (x y : HI.Site L) (θ s : ℝ) : Matrix (Spin L × Spin L) (Spin L × Spin L) ℂ :=
  (1/2:ℂ) • ((Real.exp θ : ℂ) • ((l1 (bS L x))ᴴ * l1 (bS L y) + (l2 (bS L x))ᴴ * l2 (bS L y)) + (Real.exp (-θ) : ℂ) • ((l1 (bS L x))ᴴ * l1 (bS L y) + (l2 (bS L x))ᴴ * l2 (bS L y))ᴴ) +
    (s:ℂ) • ((Real.exp θ : ℂ) • ((l1 (bS L x))ᴴ * l2 (bS L y) + (l2 (bS L x))ᴴ * l1 (bS L y)) - (Real.exp (-θ) : ℂ) • ((l1 (bS L x))ᴴ * l2 (bS L y) + (l2 (bS L x))ᴴ * l1 (bS L y))ᴴ)
/-- weight per unit of rescaled time, divided by `τ`, of the move `(y,x): (a,b) → (a',b')` in `FH.weight`/`FHG.weightT`: amplitude `1/2`, tilt `e^{θ·disp}`, `1 + s·skw` -/
def mvW (hor : Bool) (θ s : ℝ) (a b a' b' : Letter) : ℝ :=
  if ordMove a b a' b' = true then 1/2 * Real.exp (θ * ((a.n - a'.n : ℤ) : ℝ)) * (1 + s * FHG.skw hor (.move (0,0) hor a b a' b')) else 0
/-- the same is `amplitude/τ`, `disp`, `skw` of the encoding -/
lemma mvW_amp (P : Params) (hor : Bool) (θ s g : ℝ) (a b a' b' : Letter) (h : ordMove a b a' b' = true) :
    P.τ * mvW hor θ s a b a' b' = amplitude P g (.move (0,0) hor a b a' b') * Real.exp (θ * ((a.n - a'.n : ℤ) : ℝ)) * (1 + s * FHG.skw hor (.move (0,0) hor a b a' b')) := by
  unfold mvW amplitude; rw [if_pos h]; ring
def pX (a b c d : V4) : ℝ := if ((a = (true,false) ∧ c = (false,false)) ∨ (a = (true,true) ∧ c = (true,false))) ∧ ((b = (false,false) ∧ d = (true,false)) ∨ (b = (true,false) ∧ d = (true,true))) then 1 else 0
def pZ (a b c d : V4) : ℝ := if ((a = (false,true) ∧ c = (false,false)) ∨ (a = (true,true) ∧ c = (false,true))) ∧ ((b = (false,false) ∧ d = (false,true)) ∨ (b = (false,true) ∧ d = (true,true))) then 1 else 0
lemma pX_e (a b c d : V4) : ppᴴ a c * pp b d = ((pX a b c d : ℝ) : ℂ) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> simp [pp, pX, conjTranspose_apply]
lemma pZ_e (a b c d : V4) : rr'ᴴ a c * rr' b d = ((pZ a b c d : ℝ) : ℂ) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;> simp [rr', pZ, conjTranspose_apply]
/-- the 256 cases: final letters `a, b` at `x, y`, initial letters `c, d` -/
lemma loc_mv (hor : Bool) (θ s : ℝ) (a b c d : V4) :
    1/2 * (Real.exp θ * (pX a b c d + pZ a b c d) + Real.exp (-θ) * (pX c d a b + pZ c d a b)) + s * (Real.exp θ * (pX a b c d - pZ a b c d) - Real.exp (-θ) * (pX c d a b - pZ c d a b)) =
      mvW hor θ s (lt d) (lt c) (lt b) (lt a) := by
  obtain ⟨a1, a2⟩ := a; obtain ⟨b1, b2⟩ := b; obtain ⟨c1, c2⟩ := c; obtain ⟨d1, d2⟩ := d
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> cases c1 <;> cases c2 <;> cases d1 <;> cases d2 <;>
    simp [pX, pZ, lt, mvW, ordMove, FHG.skw, Letter.n, Letter.blank, Letter.single] <;> ring
lemma tw_hop (x y : HI.Site L) : tw ((l1 (bS L x))ᴴ * l1 (bS L y) + (l2 (bS L x))ᴴ * l2 (bS L y)) = emb x ppᴴ * emb y pp + emb x rr'ᴴ * emb y rr' := by
  rw [tw_add, tw_mul, tw_mul, tw_star, tw_star, tw1, tw1, tw2, tw2, sgs, sgs, ← smul_add, ← Mp_e, ← Mr_e, ← Mp_e, ← Mr_e, ← emb_star, ← emb_star]
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_I]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, neg_smul, neg_mul, Complex.I_mul_I]
  match_scalars <;> first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq | linear_combination (1/2:ℂ) * Complex.I_sq | linear_combination (-1/2:ℂ) * Complex.I_sq
lemma tw_crs (x y : HI.Site L) : tw ((l1 (bS L x))ᴴ * l2 (bS L y) + (l2 (bS L x))ᴴ * l1 (bS L y)) = emb x ppᴴ * emb y pp - emb x rr'ᴴ * emb y rr' := by
  rw [tw_add, tw_mul, tw_mul, tw_star, tw_star, tw1, tw1, tw2, tw2, sgs, sgs, ← smul_add, ← Mp_e, ← Mr_e, ← Mp_e, ← Mr_e, ← emb_star, ← emb_star]
  rw [conjTranspose_add, conjTranspose_sub, conjTranspose_smul, Complex.star_def, Complex.conj_I]
  simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, neg_smul, neg_mul, Complex.I_mul_I]
  match_scalars <;> first | ring1 | linear_combination Complex.I_sq | linear_combination -Complex.I_sq | linear_combination (1/2:ℂ) * Complex.I_sq | linear_combination (-1/2:ℂ) * Complex.I_sq
open Classical in
/-- **moves**: from the word `t` to the word `r`; first site `y` (`nbr y hor = x`), as in `FreeEvent.move y hor a b a' b'` -/
theorem edge_letters {x y : HI.Site L} (h : x ≠ y) (hor : Bool) (θ s : ℝ) (r t : T4 L) :
    tw (bondG x y θ s) r t = if off2 x y r t then ((mvW hor θ s (lt (t y)) (lt (t x)) (lt (r y)) (lt (r x)) : ℝ) : ℂ) else 0 := by
  have sym : off2 x y t r ↔ off2 x y r t := ⟨fun k z a b => (k z a b).symm, fun k z a b => (k z a b).symm⟩
  unfold bondG
  rw [tw_add, tw_smul, tw_add, tw_smul, tw_smul, tw_star, tw_hop, tw_smul, tw_sub, tw_smul, tw_smul, tw_star, tw_crs]
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, conjTranspose_apply, conjTranspose_apply]
  simp only [Matrix.add_apply, Matrix.sub_apply, smul_eq_mul, emb2 h, sym, pX_e, pZ_e]
  by_cases k : off2 x y r t
  · simp only [if_pos k, Complex.star_def, map_add, map_sub, Complex.conj_ofReal]
    rw [← loc_mv]; push_cast; ring
  · simp only [if_neg k, add_zero, sub_zero, star_zero, mul_zero]
open Classical in
/-- **pins**: rate `√2 g` for each of `e ↔ c ↔ d` -/
theorem pin_letters (x : HI.Site L) (r t : T4 L) :
    tw (l1 (bS L x + (bS L x)ᴴ) + l2 (bS L x + (bS L x)ᴴ)) r t = if (∀ z, z ≠ x → r z = t z) ∧ pinMove (lt (t x)) (lt (r x)) = true then ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
  have e : ∀ A : SOp L, l1 (A + Aᴴ) = l1 A + (l1 A)ᴴ ∧ l2 (A + Aᴴ) = l2 A + (l2 A)ᴴ := fun A => by
    unfold l1 l2; rw [add_kronecker, kronecker_add, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one]; exact ⟨rfl, rfl⟩
  have sq : sg2 + sg2 = ((Real.sqrt 2 : ℝ) : ℂ) := by
    unfold sg2; rw [← Complex.ofReal_add]; congr 1
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num); have p : Real.sqrt 2 ≠ 0 := by positivity
    field_simp; linarith
  have f : tw (l1 (bS L x + (bS L x)ᴴ) + l2 (bS L x + (bS L x)ᴴ)) = ((Real.sqrt 2 : ℝ) : ℂ) • (emb x pp + emb x ppᴴ) := by
    rw [(e _).1, (e _).2, tw_add, tw_add, tw_add, tw_star, tw_star, tw1, tw2, ← Mp_e, ← Mr_e, conjTranspose_smul, conjTranspose_smul, conjTranspose_add, conjTranspose_sub, conjTranspose_smul, emb_star, emb_star, Complex.star_def, sg2_c, Complex.conj_I, ← sq]
    module
  rw [f, Matrix.smul_apply, Matrix.add_apply, emb_ap, emb_ap]
  by_cases k : ∀ z, z ≠ x → r z = t z
  · have k' : ((∀ z, z ≠ x → r z = t z) ∧ pinMove (lt (t x)) (lt (r x)) = true) ↔ pinMove (lt (t x)) (lt (r x)) = true := ⟨And.right, fun h => ⟨k, h⟩⟩
    rw [if_pos k, if_pos k, if_congr k' rfl rfl]
    have : ∀ a b : V4, ((Real.sqrt 2 : ℝ) : ℂ) • (pp a b + ppᴴ a b) = if pinMove (lt b) (lt a) = true then ((Real.sqrt 2 : ℝ) : ℂ) else 0 := by
      rintro ⟨a1, a2⟩ ⟨b1, b2⟩; cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [pp, lt, pinMove, conjTranspose_apply]
    exact this _ _
  · rw [if_neg k, if_neg k, if_neg fun h => k h.1]; simp
/-- **the count** `n_x` of the letter -/
theorem cnt_letters (x : HI.Site L) : tw (n2 x) = diagonal fun t : T4 L => (((lt (t x)).n : ℝ) : ℂ) := by
  rw [Pm.tw_n]; ext r t; rw [cx_ap]
  by_cases h : r = t
  · subst h; rw [diagonal_apply_eq, diagonal_apply_eq]; congr 1; unfold nv
    rcases r x with ⟨a, b⟩; cases a <;> cases b <;> norm_num [lt, Letter.n]
  · rw [diagonal_apply_ne _ h, diagonal_apply_ne _ h, Complex.ofReal_zero]
end FH.P
#print axioms FH.P.edge_letters
#print axioms FH.P.pin_letters
#print axioms FH.P.cnt_letters

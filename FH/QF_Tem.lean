/-
FH.QF_Tem: the seam words read on rectangles; sums over rectangles of whole elementary tiles. No axioms, no `sorry`.
-/
import FH.QF_Bx
open MeasureTheory
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin
/-- a rectangle of whole tiles -/
theorem rcix {ι : Type*} {s : Finset ι} {p q : ι → ℝ} {A C : ℕ → ℝ} {N M : ℕ} {l : ℝ} (hA : Gr A N l) (hC : Gr C M l) (hp : ∀ i ∈ s, (A 0 ≤ p i ∧ p i < A N) ∧ C 0 ≤ q i ∧ q i < C M) {b1 b2 c1 c2 : ℕ} (hb : b1 ≤ b2) (hb' : b2 ≤ N) (hc : c1 ≤ c2) (hc' : c2 ≤ M) {B : Type*} [AddCommMonoid B] (f : ι → B) :
    ∑ i ∈ rc s p q (A b1) (A b2) (C c1) (C c2), f i = ∑ b ∈ Finset.Ico b1 b2, ∑ c ∈ Finset.Ico c1 c2, ∑ i ∈ tl s p q A C b c, f i := by
  classical
  unfold rc
  rw [fib hA hC hp]
  have loc : ∀ {A : ℕ → ℝ} {N : ℕ}, Gr A N l → ∀ {b b1 b2 : ℕ}, b < N → b1 ≤ b2 → b2 ≤ N → ∀ {y : ℝ}, A b ≤ y ∧ y < A (b + 1) → ((A b1 ≤ y ∧ y < A b2) ↔ b1 ≤ b ∧ b < b2) := fun {A N} h {b b1 b2} hb h1 h2 {y} hy => by
    constructor
    · rintro ⟨a, a'⟩
      constructor
      · by_contra hc; have := h.mono (show b + 1 ≤ b1 by omega) (h1.trans h2); linarith [hy.2]
      · by_contra hc; have := h.mono (show b2 ≤ b by omega) hb.le; linarith [hy.1]
    · rintro ⟨a, a'⟩; exact ⟨(h.mono a hb.le).trans hy.1, hy.2.trans_le (h.mono a' h2)⟩
  have e : ∀ b ∈ Finset.range N, ∀ c ∈ Finset.range M, ∑ i ∈ (tl s p q A C b c).filter (fun i => (A b1 ≤ p i ∧ p i < A b2) ∧ C c1 ≤ q i ∧ q i < C c2), f i = if b ∈ Finset.Ico b1 b2 then (if c ∈ Finset.Ico c1 c2 then ∑ i ∈ tl s p q A C b c, f i else 0) else 0 := fun b h1 c h2 => by
    rw [Finset.mem_range] at h1 h2
    simp only [Finset.mem_Ico]
    have k : ∀ i ∈ tl s p q A C b c, ((A b1 ≤ p i ∧ p i < A b2) ∧ C c1 ≤ q i ∧ q i < C c2) ↔ (b1 ≤ b ∧ b < b2) ∧ c1 ≤ c ∧ c < c2 := fun i hi => by
      have := (Finset.mem_filter.1 hi).2; rw [loc hA h1 hb hb' this.1, loc hC h2 hc hc' this.2]
    rw [Finset.filter_congr k]
    split_ifs with x y
    · rw [Finset.filter_true_of_mem fun _ _ => ⟨x, y⟩]
    · rw [Finset.filter_false_of_mem fun _ _ h => y h.2]; rfl
    · rw [Finset.filter_false_of_mem fun _ _ h => x h.1]; rfl
  rw [Finset.sum_congr rfl fun b hb => Finset.sum_congr rfl fun c hc => e b hb c hc]
  have sw : ∀ (N b1 b2 : ℕ) (g : ℕ → B), b2 ≤ N → ∑ b ∈ Finset.range N, (if b ∈ Finset.Ico b1 b2 then g b else 0) = ∑ b ∈ Finset.Ico b1 b2, g b := fun N b1 b2 g h => by
    rw [← Finset.sum_filter]; congr 1; ext b; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have : ∀ b, ∑ c ∈ Finset.range M, (if b ∈ Finset.Ico b1 b2 then (if c ∈ Finset.Ico c1 c2 then ∑ i ∈ tl s p q A C b c, f i else 0) else 0) = if b ∈ Finset.Ico b1 b2 then ∑ c ∈ Finset.Ico c1 c2, ∑ i ∈ tl s p q A C b c, f i else 0 := fun b => by
    split_ifs with h
    · exact sw M c1 c2 _ hc'
    · exact Finset.sum_const_zero
  rw [Finset.sum_congr rfl fun b _ => this b]; exact sw N b1 b2 _ hb'
section
variable {ι : Type} {D : Cx ι} {Q : Box} {ℓ : ℝ} {ph : Phase} {sd : ι → ℝ} {Pal : Palette} {ν : ℝ} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2}
def u2 (G : Gd) (ν : ℝ) (F : Fin 3 → N3 → ℤ) (p a b : ℕ) : ℝ := (F 2 ![a, b, p] : ℝ) - ν * (mS G a b).card
/-- centred counts on index rectangles -/
theorem tix {G : Gd} (hG : G.Ok Q ℓ) (p : ℕ) {a1 a2 b1 b2 : ℕ} (ha : a1 ≤ a2) (ha' : a2 ≤ G.N) (hb : b1 ≤ b2) (hb' : b2 ≤ G.N) :
    |∑ a ∈ Finset.Ico a1 a2, ∑ b ∈ Finset.Ico b1 b2, ((cn G ν F p a b : ℝ) - ν * (el G a b).card) - mx (gz G.R (u2 G ν F p)) a1 a2 b1 b2| ≤ 2 := by
  let g : ℕ → ℕ → ℝ := fun a b => ((G.X 0 a - G.X 0 0 : ℤ) : ℝ) * (G.X 1 b - G.X 1 0 : ℤ)
  have e1 : ∀ a ∈ Finset.Ico a1 a2, ∀ b ∈ Finset.Ico b1 b2, ((el G a b).card : ℝ) = mx g a (a + 1) b (b + 1) := fun a h1 b h2 => by
    rw [Finset.mem_Ico] at h1 h2
    rw [el_card hG (by omega) (by omega)]; simp only [mx, g]; push_cast; ring
  have e2 : ∑ a ∈ Finset.Ico a1 a2, ∑ b ∈ Finset.Ico b1 b2, ((cn G ν F p a b : ℝ) - ν * (el G a b).card) = ((mx (fun a b => round (hz G ν (fun i k => F 2 ![i, k, p]) a b)) a1 a2 b1 b2 : ℤ) : ℝ) - ν * mx g a1 a2 b1 b2 := by
    rw [← rd_sum _ ha hb, ← sum_mx g ha hb]
    push_cast; simp only [Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun a h1 => Finset.sum_congr rfl fun b h2 => by rw [e1 a h1 b h2]
  have e3 : mx (hz G ν (fun i k => F 2 ![i, k, p])) a1 a2 b1 b2 = mx (gz G.R (u2 G ν F p)) a1 a2 b1 b2 + ν * mx g a1 a2 b1 b2 := by
    have : hz G ν (fun i k => F 2 ![i, k, p]) = fun a b => gz G.R (u2 G ν F p) a b + ν * g a b := rfl
    rw [this]; unfold mx; simp only; ring
  have := mx_round (hz G ν (fun i k => F 2 ![i, k, p])) a1 a2 b1 b2
  rw [e3] at this; rw [e2]
  rwa [show ∀ x y z : ℝ, x - z - y = x - (y + z) by intros; ring]
theorem tl_el (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {i : ι} (hi : i ∈ D.I) {a b : ℕ} (ha : a < nn D i 0) (hb : b < nn D i 1) :
    tl (D.V ph sd i).sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) (Ap D i 0) (Ap D i 1) a b = el D.G (D.lo i 0 * D.G.R + a) (D.lo i 1 * D.G.R + b) := by
  classical
  have l := hF.lt i hi
  have e1 := nn_e (D := D) (l 0).1; have e2 := nn_e (D := D) (l 1).1
  have m1 := mulR hG (l 0).2; have m2 := mulR hG (l 1).2
  ext x
  simp only [tl, el, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
  have c : ((Ap D i 0 a ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < Ap D i 0 (a + 1)) ∧ Ap D i 1 b ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < Ap D i 1 (b + 1)) ↔ (D.G.X 0 (D.lo i 0 * D.G.R + a) ≤ x.1 ∧ x.1 < D.G.X 0 (D.lo i 0 * D.G.R + a + 1)) ∧ D.G.X 1 (D.lo i 1 * D.G.R + b) ≤ x.2 ∧ x.2 < D.G.X 1 (D.lo i 1 * D.G.R + b + 1) := by
    show (((D.G.X 0 _ : ℤ) : ℝ) ≤ _ ∧ _ < ((D.G.X 0 _ : ℤ) : ℝ)) ∧ ((D.G.X 1 _ : ℤ) : ℝ) ≤ _ ∧ _ < ((D.G.X 1 _ : ℤ) : ℝ) ↔ _
    simp only [Int.cast_le, Int.cast_lt]; rfl
  rw [c]
  refine ⟨fun h => h.2, fun h => ⟨(mem_bx hG l).2 ?_, h⟩⟩
  have mo : ∀ (d : Fin 2) {p q : ℕ}, p ≤ q → q ≤ D.G.N → D.G.X d p ≤ D.G.X d q := fun d p q h h' => by
    have := (hG.gr (dE d)).mono h h'; rw [PdE, PdE] at this; exact Int.cast_le.1 this
  exact ⟨⟨(mo 0 (Nat.le_add_right _ _) (by omega)).trans h.1.1, h.1.2.trans_le (mo 0 (by omega) m1)⟩, (mo 1 (Nat.le_add_right _ _) (by omega)).trans h.2.1, h.2.2.trans_le (mo 1 (by omega) m2)⟩
theorem st_in2 (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {i : ι} (hi : i ∈ D.I) : ∀ x ∈ (D.V ph sd i).sites, (Ap D i 0 0 ≤ (x.1 : ℝ) ∧ (x.1 : ℝ) < Ap D i 0 (nn D i 0)) ∧ Ap D i 1 0 ≤ (x.2 : ℝ) ∧ (x.2 : ℝ) < Ap D i 1 (nn D i 1) := fun x hx => by
  have l := hF.lt i hi
  have := (mem_bx hG l).1 hx
  unfold Ap; rw [nn_e (l _).1, nn_e (l _).1, add_zero, add_zero]
  exact ⟨⟨Int.cast_le.2 this.1.1, Int.cast_lt.2 this.1.2⟩, Int.cast_le.2 this.2.1, Int.cast_lt.2 this.2.2⟩
/-- tile sums of the centred seam word -/
theorem ts (P : Params) (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hN : Near4 D.G P.ν F) {i : ι} (hi : i ∈ D.I) {p : ℕ} (h0 : 0 < p) (h1 : p < D.G.M) (f : Face) {a b : ℕ} (ha : a < nn D i 0) (hb : b < nn D i 1) :
    ∑ x ∈ tl (D.V ph sd i).sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) (Ap D i 0) (Ap D i 1) a b, wS P f (sW D.G Pal P.ν F Fp p) x =
      (if f = .thi then 1 else -1) * ((cn D.G P.ν F p (D.lo i 0 * D.G.R + a) (D.lo i 1 * D.G.R + b) : ℝ) - P.ν * (el D.G (D.lo i 0 * D.G.R + a) (D.lo i 1 * D.G.R + b)).card) := by
  have l := hF.lt i hi
  have e1 := nn_e (D := D) (l 0).1; have e2 := nn_e (D := D) (l 1).1
  have m1 := mulR hG (l 0).2; have m2 := mulR hG (l 1).2
  rw [tl_el hG hF hi ha hb]; unfold wS
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  have := (sW_t (Pal := Pal) (Fp := Fp) hG hN h0 h1 (show D.lo i 0 * D.G.R + a < D.G.N by omega) (show D.lo i 1 * D.G.R + b < D.G.N by omega)).1
  unfold count at this; rw [← Int.cast_sum, this]; ring
def Fb2 (G : Gd) (ν : ℝ) (F : Fin 3 → N3 → ℤ) (Fm : ℝ) : Prop := ∀ p ≤ G.M, ∀ a < G.M, ∀ b < G.M, |u2 G ν F p a b| ≤ Fm
/-- **time faces inside `Q`** -/
theorem tem_bd (P : Params) (hν : |P.ν - 1| ≤ 1 / 400) (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) (hN : Near4 D.G P.ν F) {i : ι} (hi : i ∈ D.I) {p : ℕ} (h0 : 0 < p) (h1 : p < D.G.M) (f : Face) {Fm : ℝ} (F0 : 0 ≤ Fm) (hb : Fb2 D.G P.ν F Fm)
    {K : ℝ} (K0 : 0 ≤ K) (hK : ∀ a < D.G.N, ∀ b < D.G.N, 4 * ((el D.G a b).card : ℝ) ≤ K) {α β γ δ : ℝ} (hab : α ≤ β) (hcd : γ ≤ δ) {n m : ℝ} (hn : (β - α) / ℓ + 2 ≤ n) (hm : (δ - γ) / ℓ + 2 ≤ m) :
    |∑ x ∈ rc (D.V ph sd i).sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) α β γ δ, wS P f (sW D.G Pal P.ν F Fp p) x| ≤ Fm / D.G.R ^ 2 * (n * m) + (2 + 2 * K) * (1 + n + m) := by
  have l := hF.lt i hi
  have e1 := nn_e (D := D) (l 0).1; have e2 := nn_e (D := D) (l 1).1
  have m1 := mulR hG (l 0).2; have m2 := mulR hG (l 1).2
  have sgn : |(if f = Face.thi then (1:ℝ) else -1)| = 1 := by split_ifs <;> simp
  refine rect_bd (Ap_g hG hF hi 0) (Ap_g hG hF hi 1) (st_in2 hG hF hi) (fun a ha b hb' => ?_) K0 (U := Fm / D.G.R ^ 2) (E := 2) (by positivity) (by norm_num) (fun a1 a2 b1 b2 h3 h4 h5 h6 => ?_) hab hcd hn hm
  · have one : ∀ x, |wS P f (sW D.G Pal P.ν F Fp p) x| ≤ 4 := fun x => by
      unfold wS; rw [abs_mul, sgn, one_mul]
      have a := n_bd (sW D.G Pal P.ν F Fp p x); have b := abs_le.1 hν
      rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2]
    refine (Finset.sum_le_card_nsmul _ _ 4 fun x _ => one x).trans ?_
    rw [nsmul_eq_mul, tl_el hG hF hi ha hb', mul_comm]; exact hK _ (by omega) _ (by omega)
  · rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb' => ts P hG hF hN hi h0 h1 f ((Finset.mem_Ico.1 ha).2.trans_le h4) ((Finset.mem_Ico.1 hb').2.trans_le h6)]
    simp only [← Finset.mul_sum]
    rw [abs_mul, sgn, one_mul]
    set o1 := D.lo i 0 * D.G.R with ho1; set o2 := D.lo i 1 * D.G.R with ho2
    have T := tix (ν := P.ν) (F := F) hG p (show o1 + a1 ≤ o1 + a2 by omega) (by omega) (show o2 + b1 ≤ o2 + b2 by omega) (by omega)
    have e : ∑ a ∈ Finset.Ico (o1 + a1) (o1 + a2), ∑ b ∈ Finset.Ico (o2 + b1) (o2 + b2), ((cn D.G P.ν F p a b : ℝ) - P.ν * (el D.G a b).card) = ∑ a ∈ Finset.Ico a1 a2, ∑ b ∈ Finset.Ico b1 b2, ((cn D.G P.ν F p (o1 + a) (o2 + b) : ℝ) - P.ν * (el D.G (o1 + a) (o2 + b)).card) := by
      simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_add_left, Nat.add_assoc]
    rw [e] at T
    have b' := rd_bd hG.R0 (u2 D.G P.ν F p) F0 (show o1 + a1 ≤ o1 + a2 by omega) (show o2 + b1 ≤ o2 + b2 by omega) fun a' ha' b' hb' => hb p h1.le _ (divR hG.R0 (show a' < D.G.N by omega)).1 _ (divR hG.R0 (show b' < D.G.N by omega)).1
    rw [Nat.add_sub_add_left, Nat.add_sub_add_left] at b'
    have := abs_sub_abs_le_abs_sub (∑ a ∈ Finset.Ico a1 a2, ∑ b ∈ Finset.Ico b1 b2, ((cn D.G P.ν F p (o1 + a) (o2 + b) : ℝ) - P.ν * (el D.G (o1 + a) (o2 + b)).card)) (mx (gz D.G.R (u2 D.G P.ν F p)) (o1 + a1) (o1 + a2) (o2 + b1) (o2 + b2))
    have p1 : (0:ℝ) ≤ ((a2 - a1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have p2 : (0:ℝ) ≤ ((b2 - b1 : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
/-- the sites of a time face in a face of `Q` -/
theorem rc_Q (hG : D.G.Ok Q ℓ) (hF : Fam D.I D.G.M D.lo D.hi) {i : ι} (hi : i ∈ D.I) {α β γ δ : ℝ} (h1 : Ap D i 0 0 ≤ α) (h2 : β ≤ Ap D i 0 (nn D i 0)) (h3 : Ap D i 1 0 ≤ γ) (h4 : δ ≤ Ap D i 1 (nn D i 1)) :
    rc (D.V ph sd i).sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) α β γ δ = rc Q.sites (fun x => (x.1 : ℝ)) (fun x => (x.2 : ℝ)) α β γ δ := by
  classical
  have l := hF.lt i hi
  unfold Ap at h1 h2 h3 h4; rw [nn_e (l _).1] at h2 h4; rw [add_zero] at h1 h3
  ext x; simp only [rc, Finset.mem_filter]
  refine ⟨fun h => ⟨((lay_of (ph := ph) (sd := sd) hG hF).D.sub i hi).1 h.1, h.2⟩, fun h => ⟨(mem_bx hG l).2 ?_, h.2⟩⟩
  obtain ⟨-, ⟨a, b⟩, c, d⟩ := h
  exact ⟨⟨(Int.cast_le (R := ℝ)).1 (h1.trans a), (Int.cast_lt (R := ℝ)).1 (b.trans_le h2)⟩, (Int.cast_le (R := ℝ)).1 (h3.trans c), (Int.cast_lt (R := ℝ)).1 (d.trans_le h4)⟩
end
end FH.QF
#print axioms FH.QF.tem_bd

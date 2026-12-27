/-
FH.W14_Couple. The a-coupling at the vertices (failed visits, Q_e J_e Q_e).

The exchange letter with a failure in the other layer is Q (b_{z'}† b_z in both layers) Q / 2. The crossed operator is
its conjugate under the exchange of the two layers AT ONE SITE, which is diagonal in the site basis (`od`). So both have the
same nonzero entries, with ratio ±2, and Q_e J_e Q_e is carried by the exchange letters of the bond e, for both axes. The skew
letters (which vanish off the axis `hor`) are not used: their a-slope is 0.
-/
import FH.W13_Repairs
import FH.PC_A5c
import FH.PD_Lab
open Matrix FH.HI FH.HR FH.HX FH.P FH.PA
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.W14
open Classical FH.PC

section swap
variable {D : Local} (b : SBas D) (s : FHG.Shape)

/-- sign of the exchange of the two layers at one site -/
def sw (i : b.Λ) : ℂ := if b.od i then -1 else 1
theorem sw_sq (i : b.Λ) : sw b i * sw b i = 1 := by unfold sw; split_ifs <;> norm_num
theorem sw_star (i : b.Λ) : star (sw b i) = sw b i := by unfold sw; split_ifs <;> simp

variable {s}
def flp (x : s.V) (p : (s.V → Loc) × (s.V → Loc)) : (s.V → Loc) × (s.V → Loc) :=
  (Function.update p.1 x (p.2 x), Function.update p.2 x (p.1 x))
theorem flp_1 (x y : s.V) (p) : (flp x p).1 y = if y = x then p.2 x else p.1 y := by unfold flp; simp [Function.update_apply]
theorem flp_2 (x y : s.V) (p) : (flp x p).2 y = if y = x then p.1 x else p.2 y := by unfold flp; simp [Function.update_apply]
theorem flp_flp (x : s.V) (p) : flp x (flp x p) = p := by
  unfold flp; ext y : 2 <;> by_cases h : y = x <;> simp [h]
def flpE (x : s.V) : (s.V → Loc) × (s.V → Loc) ≃ (s.V → Loc) × (s.V → Loc) :=
  ⟨flp x, flp x, flp_flp x, flp_flp x⟩

def tq (x : s.V) (p : (s.V → Loc) × (s.V → Loc)) : ℂ :=
  Ks s p * Ks s (flp x p) * (-1) ^ (pL (p.1 x) * pL (p.2 x))

theorem Um_flp (β : s.V → b.Λ) (x : s.V) (p) : Um b s β (flp x p) = sw b (β x) * tq x p * Um b s β p := by
  have k : b.u (β x) (p.2 x, p.1 x) = sw b (β x) * (-1) ^ (pL (p.1 x) * pL (p.2 x)) * b.u (β x) (p.1 x, p.2 x) := by
    have h := b.hod (β x) (p.1 x, p.2 x)
    have q : ((-1:ℂ) ^ (pL (p.1 x) * pL (p.2 x))) * (-1) ^ (pL (p.1 x) * pL (p.2 x)) = 1 := by
      rw [← mul_pow]; norm_num
    dsimp only at h
    calc _ = ((-1:ℂ) ^ (pL (p.1 x) * pL (p.2 x)) * (-1) ^ (pL (p.1 x) * pL (p.2 x))) * b.u (β x) (p.2 x, p.1 x) := by rw [q, one_mul]
      _ = (-1:ℂ) ^ (pL (p.1 x) * pL (p.2 x)) * ((-1) ^ (pL (p.1 x) * pL (p.2 x)) * b.u (β x) (p.2 x, p.1 x)) := by ring
      _ = _ := by rw [h]; unfold sw; ring
  have off : ∏ y ∈ Finset.univ.erase x, b.u (β y) ((flp x p).1 y, (flp x p).2 y) =
      ∏ y ∈ Finset.univ.erase x, b.u (β y) (p.1 y, p.2 y) := Finset.prod_congr rfl fun y hy => by
    unfold flp; simp only [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
  have at' : b.u (β x) ((flp x p).1 x, (flp x p).2 x) = b.u (β x) (p.2 x, p.1 x) := by unfold flp; simp
  unfold Um
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x), off, at', k, ← Finset.mul_prod_erase Finset.univ (fun y => b.u (β y) (p.1 y, p.2 y)) (Finset.mem_univ x)]
  unfold tq
  simp only [star_mul', Ks_star, sw_star, star_pow, star_neg, star_one]
  linear_combination (-(sw b (β x) * Ks s (flp x p) * (-1) ^ (pL (p.1 x) * pL (p.2 x)) * star (b.u (β x) (p.1 x, p.2 x)) *
    star (∏ y ∈ Finset.univ.erase x, b.u (β y) (p.1 y, p.2 y)))) * Ks_sq s p

/-- equal parities at every site of both layers -/
def Pq (p q : (s.V → Loc) × (s.V → Loc)) : Prop := ∀ y, pL (p.1 y) % 2 = pL (q.1 y) % 2 ∧ pL (p.2 y) % 2 = pL (q.2 y) % 2
theorem Pq.ks {p q : (s.V → Loc) × (s.V → Loc)} (h : Pq p q) : Ks s p = Ks s q := by
  unfold PA.Ks; refine Finset.prod_congr rfl fun y _ => Finset.prod_congr rfl fun z _ => ?_
  rw [(m1c (h y).1 _).1, (m1c (h z).2 _).2]
theorem Pq.flp {p q : (s.V → Loc) × (s.V → Loc)} (h : Pq p q) (x : s.V) : Pq (flp x p) (flp x q) := fun y => by
  unfold W14.flp; by_cases e : y = x
  · subst e; simpa using (h y).symm
  · simpa [e] using h y
theorem Pq.tq {p q : (s.V → Loc) × (s.V → Loc)} (h : Pq p q) (x : s.V) : tq x p = tq x q := by
  unfold W14.tq; rw [h.ks, (h.flp x).ks, (m1c (h x).1 _).1, (m1c (h x).2 _).2]
theorem tq_sq (x : s.V) (p) : tq x p * tq x p = 1 := by
  have q : ((-1:ℂ) ^ (pL (p.1 x) * pL (p.2 x))) * (-1) ^ (pL (p.1 x) * pL (p.2 x)) = 1 := by rw [← mul_pow]; norm_num
  unfold tq
  linear_combination (Ks s (flp x p) * Ks s (flp x p) * ((-1) ^ (pL (p.1 x) * pL (p.2 x)) * (-1) ^ (pL (p.1 x) * pL (p.2 x)))) * Ks_sq s p +
    ((-1) ^ (pL (p.1 x) * pL (p.2 x)) * (-1) ^ (pL (p.1 x) * pL (p.2 x))) * Ks_sq s (flp x p) + q

theorem emb_split (x : s.V) (O : Matrix Loc Loc ℂ) (u v : s.V → Loc) :
    emb x O u v = O (u x) (v x) * ∏ y ∈ Finset.univ.erase x, (1 : Matrix Loc Loc ℂ) (u y) (v y) := by
  unfold emb prodEmb
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ x)]
  dsimp only
  rw [if_pos rfl]
  congr 1; exact Finset.prod_congr rfl fun y hy => by rw [if_neg (Finset.ne_of_mem_erase hy)]
theorem one_split (x : s.V) (u v : s.V → Loc) : (1 : Matrix (s.V → Loc) (s.V → Loc) ℂ) u v =
    (1 : Matrix Loc Loc ℂ) (u x) (v x) * ∏ y ∈ Finset.univ.erase x, (1 : Matrix Loc Loc ℂ) (u y) (v y) := by
  rw [Finset.mul_prod_erase Finset.univ (fun y => (1 : Matrix Loc Loc ℂ) (u y) (v y)) (Finset.mem_univ x)]
  simp only [Matrix.one_apply, funext_iff, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, true_implies]

/-- M' is M with the layers exchanged at x (in the occupation basis, with the signs) -/
def Fl (x : s.V) (M M' : M2 s) : Prop := ∀ p q, tq x p * tq x q * M (flp x p) (flp x q) = M' p q

theorem Fl.mul {x : s.V} {M M' N N' : M2 s} (h : Fl x M M') (k : Fl x N N') : Fl x (M * N) (M' * N') := fun p q => by
  rw [Matrix.mul_apply, Matrix.mul_apply, ← (flpE x).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← h, ← k]
  change _ * (M _ (flp x r) * N (flp x r) _) = _
  linear_combination (-(tq x p * tq x q * M (flp x p) (flp x r) * N (flp x r) (flp x q))) * tq_sq x r
theorem Fl.add {x : s.V} {M M' N N' : M2 s} (h : Fl x M M') (k : Fl x N N') : Fl x (M + N) (M' + N') := fun p q => by
  rw [Matrix.add_apply, Matrix.add_apply, ← h, ← k]; ring
theorem tq_star (x : s.V) (p) : star (tq x p) = tq x p := by unfold tq; simp only [star_mul', Ks_star, star_pow, star_neg, star_one]
theorem Fl.star {x : s.V} {M M' : M2 s} (h : Fl x M M') : Fl x Mᴴ M'ᴴ := fun p q => by
  rw [Matrix.conjTranspose_apply, Matrix.conjTranspose_apply, ← h]; simp only [star_mul', tq_star]; ring

theorem Fl.sit {x : s.V} {M M' : M2 s} (h : Fl x M M') (β α : s.V → b.Λ) :
    sit b s M β α = sw b (β x) * sw b (α x) * sit b s M' β α := by
  have ex (M : M2 s) : PA.sit b s M β α = ∑ q, ∑ p, Um b s β p * M p q * Star.star (Um b s α q) := by
    unfold PA.sit; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
  rw [ex, ex, ← (flpE x).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← (flpE x).sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  change Um b s β (flp x p) * M (flp x p) (flp x q) * Star.star (Um b s α (flp x q)) = _
  rw [Um_flp, Um_flp, ← h p q]
  simp only [star_mul', sw_star, tq_star]; ring

/-- parity along a one-site operator -/
theorem emb_par (x : s.V) {O : Matrix Loc Loc ℂ} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) {u v : s.V → Loc}
    (h : emb x O u v ≠ 0) (y : s.V) : pL (u y) % 2 = pL (v y) % 2 := by
  rw [emb_split] at h
  by_cases k : y = x
  · subst k; exact hO _ _ (left_ne_zero_of_mul h)
  · have := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul h) y (Finset.mem_erase.2 ⟨k, Finset.mem_univ _⟩)
    have : u y = v y := by by_contra n; exact this (Matrix.one_apply_ne n)
    rw [this]

theorem Fl.of {x : s.V} {M M' : M2 s} (e : ∀ p q, M (flp x p) (flp x q) = M' p q) (hp : ∀ p q, M' p q ≠ 0 → Pq p q) : Fl x M M' := fun p q => by
  rw [e]
  by_cases h : M' p q = 0
  · rw [h, mul_zero]
  · rw [(hp p q h).tq x, tq_sq, one_mul]

theorem par1 (x : s.V) {O : Matrix Loc Loc ℂ} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) (p q)
    (h : (l1 (emb x O) : M2 s) p q ≠ 0) : Pq p q := by
  unfold l1 at h; rw [Matrix.kroneckerMap_apply] at h
  have e1 : p.2 = q.2 := by by_contra n; exact right_ne_zero_of_mul h (Matrix.one_apply_ne n)
  exact fun y => ⟨emb_par x hO (left_ne_zero_of_mul h) y, by rw [e1]⟩
theorem par2 (x : s.V) {O : Matrix Loc Loc ℂ} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) (p q)
    (h : (l2 (emb x O) : M2 s) p q ≠ 0) : Pq p q := by
  unfold l2 at h; rw [Matrix.kroneckerMap_apply] at h
  have e1 : p.1 = q.1 := by by_contra n; exact left_ne_zero_of_mul h (Matrix.one_apply_ne n)
  exact fun y => ⟨by rw [e1], emb_par x hO (right_ne_zero_of_mul h) y⟩

theorem er_flp (x : s.V) (p q : (s.V → Loc) × (s.V → Loc)) (f : s.V → Matrix Loc Loc ℂ) :
    (∏ y ∈ Finset.univ.erase x, f y ((flp x p).1 y) ((flp x q).1 y) = ∏ y ∈ Finset.univ.erase x, f y (p.1 y) (q.1 y)) ∧
    (∏ y ∈ Finset.univ.erase x, f y ((flp x p).2 y) ((flp x q).2 y) = ∏ y ∈ Finset.univ.erase x, f y (p.2 y) (q.2 y)) := by
  constructor <;> refine Finset.prod_congr rfl fun y hy => ?_ <;> have n := Finset.ne_of_mem_erase hy
  · rw [flp_1, flp_1, if_neg n, if_neg n]
  · rw [flp_2, flp_2, if_neg n, if_neg n]

theorem fl12 (x : s.V) {O : Matrix Loc Loc ℂ} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) : Fl x (l1 (emb x O) : M2 s) (l2 (emb x O)) := by
  refine Fl.of (fun p q => ?_) (par2 x hO)
  unfold l1 l2; simp only [Matrix.kroneckerMap_apply]
  rw [emb_split, emb_split, one_split x, one_split x p.1, (er_flp x p q fun _ => 1).1, (er_flp x p q fun _ => 1).2,
    flp_1, flp_1, flp_2, flp_2, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]; ring
theorem fl21 (x : s.V) {O : Matrix Loc Loc ℂ} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) : Fl x (l2 (emb x O) : M2 s) (l1 (emb x O)) := by
  refine Fl.of (fun p q => ?_) (par1 x hO)
  unfold l1 l2; simp only [Matrix.kroneckerMap_apply]
  rw [emb_split, emb_split, one_split x, one_split x p.2, (er_flp x p q fun _ => 1).1, (er_flp x p q fun _ => 1).2,
    flp_1, flp_1, flp_2, flp_2, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]; ring

theorem emb_as (z : s.V) (O : Matrix Loc Loc ℂ) (x : s.V) (u v : s.V → Loc) : emb z O u v =
    (if x = z then O else 1) (u x) (v x) * ∏ y ∈ Finset.univ.erase x, (if y = z then O else 1) (u y) (v y) := by
  unfold emb prodEmb; rw [Finset.mul_prod_erase Finset.univ (fun y => (if y = z then O else 1) (u y) (v y)) (Finset.mem_univ x)]
theorem fl11 {x z : s.V} (ne : x ≠ z) {O : Matrix Loc Loc ℂ} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) : Fl x (l1 (emb z O) : M2 s) (l1 (emb z O)) := by
  refine Fl.of (fun p q => ?_) (par1 z hO)
  unfold l1; simp only [Matrix.kroneckerMap_apply]
  rw [emb_as z O x, emb_as z O x p.1, one_split x, one_split x p.2, (er_flp x p q fun y => if y = z then O else 1).1, (er_flp x p q fun _ => 1).2,
    flp_1, flp_1, flp_2, flp_2, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, if_neg ne]; ring
theorem fl22 {x z : s.V} (ne : x ≠ z) {O : Matrix Loc Loc ℂ} (hO : ∀ a c, O a c ≠ 0 → pL a % 2 = pL c % 2) : Fl x (l2 (emb z O) : M2 s) (l2 (emb z O)) := by
  refine Fl.of (fun p q => ?_) (par2 z hO)
  unfold l2; simp only [Matrix.kroneckerMap_apply]
  rw [emb_as z O x, emb_as z O x p.2, one_split x, one_split x p.1, (er_flp x p q fun y => if y = z then O else 1).2, (er_flp x p q fun _ => 1).1,
    flp_1, flp_1, flp_2, flp_2, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, if_neg ne]; ring

/-- **the crossed operator of a bond is the exchange operator with the layers exchanged at one end** -/
theorem fl_cross (hD : D.Good) {z z' : s.V} (ne : z ≠ z') : Fl z (Cxy D z' z : M2 s) (two ((D.bF z')ᴴ * D.bF z)) := by
  have P := fun a c => (par24 hD a c).1
  have h : (two ((D.bF z')ᴴ * D.bF z) : M2 s) = (l1 (D.bF z'))ᴴ * l1 (D.bF z) + (l2 (D.bF z'))ᴴ * l2 (D.bF z) := by
    unfold two; rw [FH.PB.k1_mul, FH.PB.k2_mul, l1_star', l2_star']
  rw [h]; unfold Cxy
  exact ((fl11 ne P).star.mul (fl21 z P)).add ((fl22 ne P).star.mul (fl12 z P))

theorem sit_QMQ (hD : D.Good) (X : Finset s.V) (M : M2 s) (β α : s.V → b.Λ) :
    sit b s (QQ' D s X * M * QQ' D s X) β α = (if ∀ x ∈ X, b.succ (β x) = true then 0 else 1) * (if ∀ x ∈ X, b.succ (α x) = true then 0 else 1) * sit b s M β α := by
  have e : sit b s (QQ' D s X) = diagonal fun α => if ∀ x ∈ X, b.succ (α x) = true then (0:ℂ) else 1 := by
    have : QQ' D s X + PP D s X = 1 := by unfold QQ'; abel
    have k : sit b s (QQ' D s X) + sit b s (PP D s X) = 1 := by rw [← sit_add', this, sit_one]
    rw [eq_sub_of_add_eq k, sit_PP b s hD, ← diagonal_one, diagonal_sub]
    congr 1; funext α; split_ifs <;> simp
  rw [sit_mul, sit_mul, e, mul_diagonal, diagonal_mul]; ring
end swap

section letter
variable {D : Local} (b : SBas D) {s : FHG.Shape} (ε : ℝ) (hor : Bool)

/-- name of the exchange letter with a failure in the other layer -/
abbrev exL (e : Bd s) (t : Bool) : Lt s := .inr (.inr (.inr (.inl (e,t))))

theorem exch_mat (hD : D.Good) (e : Bd s) (ne : bfs e ≠ bsn e) (t : Bool) : (exL e t).mat D ε hor =
    QQ' D s (Xe s e) * ((1/2:ℂ) • two (if t then (D.bF (bsn e))ᴴ * D.bF (bfs e) else ((D.bF (bsn e))ᴴ * D.bF (bfs e))ᴴ)) * QQ' D s (Xe s e) := by
  have m := FH.PB.Mb_P hD s e ne
  have m' : (FH.PB.Mb s D e)ᴴ * D.PX (Xe s e) = (FH.PB.Mb s D e)ᴴ ∧ D.PX (Xe s e) * (FH.PB.Mb s D e)ᴴ = (FH.PB.Mb s D e)ᴴ := by
    have h1 := congrArg conjTranspose m.1; have h2 := congrArg conjTranspose m.2
    rw [conjTranspose_mul, PX_herm D (Xe s e)] at h1 h2; exact ⟨h2, h1⟩
  have key : ∀ h : M1 s, D.PX (Xe s e) * h = h → h * D.PX (Xe s e) = h →
      (1/2:ℂ) • (l1 h * (1 - l2 (D.PX (Xe s e))) + l2 h * (1 - l1 (D.PX (Xe s e)))) = QQ' D s (Xe s e) * ((1/2:ℂ) • two h) * QQ' D s (Xe s e) := fun h a c => by
    have x := FH.PB.exch (PX_sq hD (Xe s e)) a c
    have cm : ((1/2:ℂ) • two h) * PP D s (Xe s e) = PP D s (Xe s e) * ((1/2:ℂ) • two h) := by
      have k : h * D.PX (Xe s e) = D.PX (Xe s e) * h := by rw [a, c]
      rw [smul_mul_assoc, mul_smul_comm]; congr 1
      unfold two; rw [add_mul, mul_add, FH.PB.PP1 hD s k, FH.PB.PP2 hD s k]
    have y := FH.PB.split (FH.PB.PP_sq hD s (Xe s e)) cm
    exact add_right_cancel (x.trans y.symm)
  cases t
  · exact key _ m'.2 m'.1
  · exact key _ m.2 m.1

/-- the crossed operator of a bond: J_e = -i (C - C†), C = C_{z'z}, z' = z + e_j -/
def JeM (D : Local) (e : Bd s) : M2 s := (-Complex.I) • (Cxy D (bsn e) (bfs e) - (Cxy D (bsn e) (bfs e))ᴴ)

/-- slope of the exchange letter -/
def wx (e : Bd s) (t : Bool) (β α : s.V → b.Λ) : ℝ :=
  (if t then -2 else 2) * (if b.od (β (bfs e)) = b.od (α (bfs e)) then 1 else -1)

theorem two_star (A : M1 s) : (two A)ᴴ = two Aᴴ := by unfold two; rw [conjTranspose_add, l1_star', l2_star']

/-- **Q_e J_e Q_e is carried by the two exchange letters of the bond e, with slopes ±2** -/
theorem fail_entry (hD : D.Good) (e : Bd s) (ne : bfs e ≠ bsn e) (β α : s.V → b.Λ) :
    sit b s (QQ' D s (Xe s e) * JeM D e * QQ' D s (Xe s e)) β α =
      ∑ t : Bool, Complex.I * (wx b e t β α : ℂ) * sit b s ((exL e t).mat D ε hor) β α := by
  have F := fl_cross hD ne
  have F' := F.star
  rw [two_star] at F'
  rw [Fintype.sum_bool, exch_mat ε hor hD e ne, exch_mat ε hor hD e ne, sit_QMQ b hD, sit_QMQ b hD, sit_QMQ b hD]
  have sub' (A B : M2 s) : sit b s (A - B) = sit b s A - sit b s B := by unfold sit; rw [Matrix.mul_sub, Matrix.sub_mul]
  unfold JeM
  rw [sit_smul', sub', sit_smul', sit_smul', Matrix.smul_apply, Matrix.sub_apply, F.sit b, F'.sit b]
  simp only [if_true, Bool.false_eq_true, if_false, Matrix.smul_apply, smul_eq_mul]
  have σ : sw b (β (bfs e)) * sw b (α (bfs e)) = if b.od (β (bfs e)) = b.od (α (bfs e)) then 1 else -1 := by
    unfold sw; cases b.od (β (bfs e)) <;> cases b.od (α (bfs e)) <;> simp
  rw [σ]; unfold wx; push_cast
  simp only [if_true, Bool.false_eq_true, if_false]
  split_ifs <;> push_cast <;> ring

/-- Q J Q is the part of J_e off the successes -/
theorem JeM_split (hD : D.Good) (e : Bd s) :
    QQ' D s (Xe s e) * JeM D e * QQ' D s (Xe s e) + PP D s (Xe s e) * JeM D e * PP D s (Xe s e) = JeM D e := by
  refine FH.PB.split (FH.PB.PP_sq hD s _) ?_
  unfold JeM; rw [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, FH.PB.C_PP hD, FH.PB.Cs_PP hD]

/-- entry of J_e on the successes of its bond -/
theorem succ_entry (hD : D.Good) (e : Bd s) (ne : bfs e ≠ bsn e) (β α : s.V → b.Λ) :
    sit b s (PP D s (Xe s e) * JeM D e * PP D s (Xe s e)) β α =
    if ((∀ x ∈ Xe s e, b.succ (β x) = true) ∧ ∀ x ∈ Xe s e, b.succ (α x) = true) ∧ ∀ z, z ∉ Xe s e → β z = α z then
      (if ordMove (b.prox (α (bfs e))) (b.prox (α (bsn e))) (b.prox (β (bfs e))) (b.prox (β (bsn e))) = true then
        Complex.I * ((-FHG.skw e.1.2 (.move (0,0) e.1.2 (b.prox (α (bfs e))) (b.prox (α (bsn e))) (b.prox (β (bfs e))) (b.prox (β (bsn e)))) / 2 : ℝ) : ℂ) else 0) else 0 := by
  let y (r : ℝ) : FHG.Fld := { b1 := 0, b2 := 0, v := 0, s := r, hor := e.1.2 }
  have e1 : JeM D e = (-Complex.I) • (Bnd s D (y 1) e - Bnd s D (y 0) e) := by
    have x (r : ℝ) : bax (y r) = 0 := by unfold bax; split_ifs <;> rfl
    have t (r : ℝ) : tiltB s (y r) e = 0 := by unfold tiltB; split_ifs <;> rfl
    have h (r : ℝ) : (y r).hor = e.1.2 := rfl
    have hs (r : ℝ) : (y r).s = r := rfl
    unfold JeM Bnd; simp only [x, t, h, hs, if_true, neg_zero, Real.exp_zero, Complex.ofReal_one, Complex.ofReal_zero, one_smul, zero_smul, add_zero, add_sub_cancel_left]
  have sub' (A B : M2 s) : sit b s (A - B) = sit b s A - sit b s B := by unfold sit; rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [e1, mul_smul_comm, smul_mul_assoc, sit_smul', mul_sub, sub_mul, sub', Matrix.smul_apply, Matrix.sub_apply,
    bond_entry b s hD _ e ne, bond_entry b s hD _ e ne]
  have t (r : ℝ) : tiltB s (y r) e = 0 := by unfold tiltB; split_ifs <;> rfl
  have k (r : ℝ) : skB s (y r) e = r := if_pos rfl
  rw [t, t, k, k]
  unfold mvW
  split_ifs
  · push_cast; simp only [zero_mul, Complex.exp_zero, smul_eq_mul]; ring
  · simp
  · simp
end letter

/-! ## the couplings -/
section coup
variable {D : Local} (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d]
open FH.C86Q

/-- **the a-slope at an ordinary event**: -skw on the axis of the event -/
def uA (a : Ac d) (i : Link d) : ℝ := match a with
  | .inl ⟨.move x h a b a' b', _⟩ => if i = ((vP d).symm (tp d x), !h) then -FHG.skw h (.move x h a b a' b') else 0
  | _ => 0

/-- **the a-slope at a vertex**: ±2 on the exchange letters of the bond, 0 on every other letter -/
def wA (h₂ : 2 ≤ d) (v : (Ysy b ε hor d).V) (i : Link d) : ℝ := match v.1 with
  | .inr (.inr (.inr (.inl (e,t)))) => if e = lkB d h₂ i then wx b e t v.2.2 v.2.1 else 0
  | _ => 0

theorem uA_le (a : Ac d) (i : Link d) : |uA d a i| ≤ 2 * onLink i a := by
  rcases a with ⟨⟨x,h,a,b,a',b'⟩ | ⟨x,a,a'⟩, m⟩ | p
  · change |if i = ((vP d).symm (tp d x), !h) then -FHG.skw h (.move x h a b a' b') else 0| ≤ 2 * (if i = ((vP d).symm (tp d x), !h) then (1:ℝ) else 0)
    split_ifs
    · rw [abs_neg, mul_one]; exact FHG.skw_le _ _ _ _ _ _ _ (evo_mem.1 m).2
    · simp
  · change |(0:ℝ)| ≤ 2 * 0; simp
  · change |(0:ℝ)| ≤ 2 * 0; simp

theorem wx_abs {s : FHG.Shape} (e : Bd s) (t : Bool) (β α : s.V → b.Λ) : |wx b e t β α| = 2 := by
  unfold wx; split_ifs <;> norm_num

theorem wA_le (h₂ : 2 ≤ d) (v : (Ysy b ε hor d).V) : ∑ i, |wA b ε hor d h₂ v i| ≤ 2 * (1 + (v.1.deg : ℝ)) := by
  have n : (0:ℝ) ≤ v.1.deg := Nat.cast_nonneg _
  unfold wA
  split
  · rename_i e t _
    have : ∀ i : Link d, |if e = lkB d h₂ i then wx b e t v.2.2 v.2.1 else 0| = if i = (lkB d h₂).symm e then 2 else 0 := fun i => by
      by_cases h : e = lkB d h₂ i
      · rw [if_pos h, if_pos (by rw [h, Equiv.symm_apply_apply]), wx_abs]
      · rw [if_neg h, if_neg fun k => h (by rw [k, Equiv.apply_symm_apply]), abs_zero]
    rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
    linarith
  · simp only [abs_zero, Finset.sum_const_zero]; linarith

/-- **the couplings of the a-probe** -/
def coupA (h₂ : 2 ≤ d) : Couplings b ε hor d := ⟨uA d, wA b ε hor d h₂, uA_le d, wA_le b ε hor d h₂⟩

theorem coupA_local (h₂ : 2 ≤ d) : FH.W13.Repairs.LocalC (coupA b ε hor d h₂) := by
  intro v i h
  change wA b ε hor d h₂ v i ≠ 0 at h
  rcases v with ⟨l, α, β⟩
  change _ ∈ l.X D ∧ _ ∈ l.X D
  unfold wA at h
  split at h
  · rename_i e t hl
    dsimp only at hl
    have k : e = lkB d h₂ i := by by_contra k; exact h (if_neg k)
    subst hl; subst k
    change _ ∈ PA.Xe (FHG.tor d) (lkB d h₂ i) ∧ _ ∈ PA.Xe (FHG.tor d) (lkB d h₂ i)
    unfold PA.Xe; rw [lkB_fs, lkB_sn]
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  · exact (h rfl).elim
end coup

#print axioms fail_entry
#print axioms succ_entry
#print axioms JeM_split
#print axioms coupA
#print axioms coupA_local
end FH.W14

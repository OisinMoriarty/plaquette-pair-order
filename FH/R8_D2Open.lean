/-
FH.R8_D2Open. Pressure-correct cubic upper bound for the unit tilt ball.
The coefficient here can depend on the exponents. D.16 continues to use
the sharper coefficient max C₁ Cb from J16.
-/
import FH.R8_D2Num
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.R8
open FH FH.DR FH.T.U
variable {P₀ : Params} {c : DConst} {S : State} {A : PriorPreds} {D : ℝ}
variable {C C₁ C₂ Cb : ℝ} {b : V3_D}

lemma mesh_cost (hs : StateOk P₀ c S) (pri : SPrior_D A c S D) (C : ℝ) :
    C * (S.P.ε₀ * (b₀ : ℝ) ^ 3 + (b₀ : ℝ) ^ 2) ≤
      (257 * |C|) * (b₀ : ℝ) ^ (2 + S.P.σ) := by
  have h : S.P.ε₀ ≤ 1 := (le_mul_of_one_le_right hs.eps pri.df).trans pri.e1
  have hε := hs.eps
  have hm : (1 : ℝ) ≤ b₀ := by norm_num [b₀]
  refine le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rpow_side hm hs.exp.σpos) (by positivity))
  rw [mul_comm 257, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  norm_num [b₀]
  linarith

def blockC (C C₂ : ℝ) := |C₂| + 257 * |C|

lemma block_cost {m : ℕ} {Q : Box} (hs : StateOk P₀ c S) (pri : SPrior_D A c S D)
    (p4 : KQ.P4 A P₀ c (fun _ _ => True) C₁ C₂)
    (hm : 1 ≤ (m : ℝ)) (ml : (m : ℝ) ≤ (1 - c.cgap) * D)
    (hq : Q.IsCube) (hle : Q.s = m) (hv : Q.vol = (m : ℝ) ^ 3)
    (h16 : c.str ≤ 16) (hb : m = b₀ ∨ n3 b ≤ DT.rad S.P m)
    (bare : openSup S c.str Q b ≤ ((S.P.p * (m : ℝ) ^ 3 + Cb * n3 b ^ 2 * (m : ℝ) ^ 3 +
      C * (S.P.ε₀ * (m : ℝ) ^ 3 + (m : ℝ) ^ 2) : ℝ) : EReal)) :
    openSup S c.str Q b ≤
      ((S.P.p * (m : ℝ) ^ 3 + (max C₁ Cb * n3 b ^ 2 +
        blockC C C₂ * (m : ℝ) ^ (S.P.σ - 1)) * (m : ℝ) ^ 3 : ℝ) : EReal) := by
  have he : (m : ℝ) ^ (S.P.σ - 1) * (m : ℝ) ^ 3 = (m : ℝ) ^ (2 + S.P.σ) := by
    have m0 : 0 < (m : ℝ) := by linarith
    rw [← Real.rpow_natCast, ← Real.rpow_add m0]
    congr 1
    push_cast
    ring
  rw [add_mul (max _ _ * _), mul_assoc (blockC _ _), he, ← add_assoc]
  have hZ : 0 ≤ (m : ℝ) ^ (2 + S.P.σ) := by positivity
  rcases hb with rfl | htilt
  · refine bare.trans (EReal.coe_le_coe_iff.2 (add_le_add (add_le_add le_rfl ?_) ?_))
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_max_right _ _) (sq_nonneg _)) (by positivity)
    · exact (mesh_cost hs pri C).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (abs_nonneg _)) hZ)
  · refine (small_open hs trivial pri p4 hm ml hq hle hv h16 htilt bare).trans ?_
    refine EReal.coe_le_coe_iff.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ hZ))
    unfold blockC
    linarith only [abs_nonneg C]

lemma side_prod {s σ : ℝ} (hs : 0 < s) :
    s ^ (σ - 1) * s ^ 3 = s ^ (2 + σ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_add hs]
  congr 1
  push_cast
  ring

lemma grid_error {τ cμ p M C A k r : ℝ} (ht : 0 < τ) (hp : |p| ≤ M)
    (ha : |A| ≤ C) (hk : 1 ≤ k) (hr : 0 ≤ r) (hrk : r ≤ k) :
    (16 + 2112 * τ) * (3 * (k + 1)) + (KQ.Kb τ cμ + |p| + |A|) * (3 * (b₀ * r)) ≤
      (6 * (16 + 2112 * τ) + 3 * b₀ * (KQ.Kb τ cμ + |M| + |C|)) * k := by
  have a1 : (16 + 2112 * τ) * (3 * (k + 1)) ≤ 6 * (16 + 2112 * τ) * k := by
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ 16 + 2112 * τ by positivity)]
  have a2 := mul_le_mul
    (add_le_add (add_le_add le_rfl (hp.trans (le_abs_self _))) (ha.trans (le_abs_self _)) :
      KQ.Kb τ cμ + |p| + |A| ≤ _) hrk hr (by unfold KQ.Kb; positivity)
  linarith only [a1, mul_le_mul_of_nonneg_left a2 (show 0 ≤ (b₀ : ℝ) by positivity)]

lemma grid_cast {m k s σ : ℝ} (hσ : 0 < σ) (hs : 1 ≤ s)
    (hk : 0 ≤ k) (hle : k * s ≤ m) : k ≤ s ^ (σ - 1) * m := by
  have s0 : 0 < s := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (by positivity))
  rw [← mul_assoc, mul_right_comm, ← Real.rpow_add_one (ne_of_gt s0), sub_add_cancel]
  exact le_mul_of_one_le_left hk (Real.one_le_rpow hs hσ.le)

def divC (P₀ : Params) (c : DConst) (q e : ℝ) :=
  6 * (16 + 2112 * P₀.τ) + 3 * b₀ * (KQ.Kb P₀.τ c.cμ + |c.Mp| + |(|q| + e)|)

lemma divC_pos (P₀ : Params) (c : DConst) (q e : ℝ) : 0 ≤ divC P₀ c q e := by
  have := P₀.hτ
  unfold divC KQ.Kb
  positivity

lemma grid_A {q t s σ e : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (hs : 1 ≤ s)
    (hσ : σ ≤ 1) (he : 0 ≤ e) : |q * t ^ 2 + e * s ^ (σ - 1)| ≤ |q| + e := by
  have p : 0 ≤ s ^ (σ - 1) := Real.rpow_nonneg (by linarith) _
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg t)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ ht h1)
  · rw [abs_of_nonneg (mul_nonneg he p)]
    exact mul_le_of_le_one_right he (Real.rpow_le_one_of_one_le_of_nonpos hs (by linarith))

lemma grid_total {q e err k m s σ p t F : ℝ} (hm : 0 < m) (hF : 0 ≤ F) (he : 0 ≤ e)
    (herr : err ≤ F * k) (hkm : k ≤ s ^ (σ - 1) * m)
    (hsl : s ^ (σ - 1) ≤ 4 * t ^ 2 + m ^ (σ - 1)) :
    p * m ^ 3 + (q * t ^ 2 + e * s ^ (σ - 1)) * m ^ 3 + err * m ^ 2 ≤
      p * m ^ 3 + (q + 4 * (e + F)) * t ^ 2 * m ^ 3 + (e + F) * m ^ (2 + σ) := by
  have a := mul_le_mul_of_nonneg_right (herr.trans (mul_le_mul_of_nonneg_left hkm hF)) (sq_nonneg m)
  have d := mul_le_mul_of_nonneg_right hsl (show 0 ≤ m ^ 3 by positivity)
  rw [add_mul, side_prod hm] at d
  linarith only [a, mul_le_mul_of_nonneg_left d (add_nonneg he hF)]

def unitC (P₀ : Params) (c : DConst) (q e : ℝ) := e + divC P₀ c q e

/-- Convert bounds for the small-tilt window into an estimate for every
    tilt of norm at most one, using only exact grid cubes. -/
theorem open_unit {Ψ : MPot} {n : ℕ} {q e : ℝ}
    (hs : StateOk P₀ c S) (hΨ : KQ.Sup S Ψ) (h0 : 0 ≤ c.str)
    (hn : 1 ≤ n) (hb : n3 b ≤ 1) (he : 0 ≤ e)
    (hsw : ∀ w : ℕ, 1 ≤ w → w ≤ n → (w = 1 ∨ n3 b ≤ DT.rad S.P (b₀ * w)) →
      ∀ Q : Box, KQ.GCube w Q → openSup S c.str Q b ≤ ((S.P.p * ((b₀ : ℝ) * w) ^ 3 +
      (q * n3 b ^ 2 + e * ((b₀ : ℝ) * w) ^ (S.P.σ - 1)) * ((b₀ : ℝ) * w) ^ 3 : ℝ) : EReal)) :
    openSup S c.str (cubeBox n) b ≤ ((S.P.p * ((b₀ : ℝ) * n) ^ 3 +
      (q + 4 * unitC P₀ c q e) * n3 b ^ 2 * ((b₀ : ℝ) * n) ^ 3 +
      unitC P₀ c q e * ((b₀ : ℝ) * n) ^ (2 + S.P.σ) : ℝ) : EReal) := by
  obtain ⟨k, w, r, hn', hk, hw, hr, hwin, hcost⟩ := grid_size hs.exp hn (n3 b)
  have hw' : w ≤ n := le_trans (Nat.le_mul_of_pos_left _ hk) (by omega)
  have hν : |S.P.ν| ≤ 6 := by
    have ν := abs_le.1 hs.d1.nu
    rw [abs_le]
    constructor <;> linarith [ν.1, ν.2]
  refine (KQ.cube_div hΨ hs.mu hν hb h0 hn' hk hw (hsw w hw hw' hwin)).trans
    (EReal.coe_le_coe_iff.2 ?_)
  have m0 : 0 < (b₀ : ℝ) * n := by unfold b₀; positivity
  have s1 : 1 ≤ (b₀ : ℝ) * w := one_le_mul_of_one_le_of_one_le
    (by norm_num [b₀]) (by exact_mod_cast hw)
  have sig : S.P.σ ≤ 1 := by linarith [hs.exp.s1, hs.exp.σpos, hs.exp.θpos, hs.exp.θγ]
  have ks : (k : ℝ) * (b₀ * (w : ℝ)) ≤ b₀ * (n : ℝ) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast (show k * w ≤ n by omega)) (by positivity)
  refine grid_total m0 (divC_pos P₀ c q e) he ?_ (grid_cast hs.exp.σpos s1 (by positivity) ks) hcost
  unfold divC
  rw [hs.same.τ]
  exact grid_error P₀.hτ hs.pr (grid_A (Real.sqrt_nonneg _) hb s1 sig he)
    (by exact_mod_cast hk) (by positivity) (by exact_mod_cast hr.le)

end FH.R8
#print axioms FH.R8.open_unit

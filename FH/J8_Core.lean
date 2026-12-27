/- The core has macroscopic dimensions at each fixed ratio.
   Rounding of spatial faces is included. -/
import FH.QF_Out
import FH.J8_Frame
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J8
open FH FH.DR FH.R8 FH.R8.Q
variable {Q B : Box} {M L D : ℝ} {u w : ℕ} {n : ℕ × ℕ × ℕ}

variable {k : ℕ} {κ : ℝ}

lemma level (hk : 5 ≤ k) : 32 ≤ 2^k := by
  exact (show 32 = 2^5 from rfl).le.trans (Nat.pow_le_pow_right (by decide) hk)

lemma gap (hk : 5 ≤ k) (hD : 0 ≤ D) : 0 ≤ D / 2^k ∧ D / 2^k ≤ D / 32 :=
  ⟨by positivity, div_le_div_of_nonneg_left hD (by norm_num) (by exact_mod_cast level hk)⟩

lemma dim (x o : ℤ) (up : Bool) {L : ℕ}
    (d : (b₀ : ℤ) ∣ x-o) (e : b₀ ∣ L) (hk : 5 ≤ k) (h : 1024 * (k : ℝ) ≤ L) :
    let m := (xplane o up x (x+L) k (2^k-2) - xplane o up x (x+L) k 2).toNat
    (L : ℝ)/2 ≤ m ∧ (m : ℝ) ≤ 2*L := by
  have l := level hk
  have a := abs_le.1 (QF.xp_ideal o up x L d e k 2 (by omega))
  have b := abs_le.1 (QF.xp_ideal o up x L d e k (2^k-2) (by omega))
  rw [Nat.cast_sub (by omega)] at b
  push_cast at a b
  have eq : ((2:ℝ)^k - 2) * ((L:ℝ) / 2^k) = L - 2*((L:ℝ)/2^k) := by
    rw [sub_mul,mul_div_cancel₀ _ (by positivity)]
  rw [eq] at b
  obtain ⟨g,g'⟩ := gap hk (Nat.cast_nonneg L)
  have z : 0 ≤ xplane o up x (x+L) k (2^k-2) - xplane o up x (x+L) k 2 := by
    rw [← Int.cast_nonneg (R := ℝ),Int.cast_sub]
    linarith [a.2,b.1]
  dsimp only
  rw [← Int.cast_natCast (R := ℝ) (Int.toNat _),Int.toNat_of_nonneg z,Int.cast_sub]
  constructor <;> linarith [a.1,a.2,b.1,b.2]

lemma dimT (hk : 5 ≤ k) (hD : 0 ≤ D) :
    D/2 ≤ D * (1 - 4 / 2 ^ k) ∧ D * (1 - 4 / 2 ^ k) ≤ 2 * D := by
  obtain ⟨g,g'⟩ := gap hk hD
  rw [mul_sub,mul_one,mul_div_left_comm]
  constructor <;> linarith

lemma dim_core (hq : Q.IsNearCube 0) (hk : 5 ≤ k) (hd : 1024 * (k:ℝ) ≤ Q.s) :
    Span (coreBox Q k hk) (Q.s/2) (2*Q.s) := by
  obtain ⟨⟨i,j,u,v⟩,e,f,g⟩ := hq
  have x := sub_eq_zero.1 (abs_nonpos_iff.1 e)
  have y := sub_eq_zero.1 (abs_nonpos_iff.1 f)
  have z := sub_eq_zero.1 (abs_nonpos_iff.1 g)
  have a := dim _ _ Q.ph.up1 i u hk (hd.trans_eq x.symm)
  have b := dim _ _ Q.ph.up2 j v hk (hd.trans_eq y.symm)
  have t := dimT hk Q.hlen.le
  rw [x] at a
  rw [y] at b
  rw [z] at t
  exact ⟨a.1,b.1,by simpa only [coreBox,z] using t.1,a.2,b.2,
    by simpa only [coreBox,z] using t.2⟩

lemma vol_low (h : Span Q (κ*D) M) (hκ : 0 < κ) (hD : 0 < D) :
    κ^3 * D^3 ≤ Q.vol := by
  rw [← mul_pow,pow_succ,sq,Box.vol]
  exact mul_le_mul (mul_le_mul h.lo1 h.lo2 (by positivity) (by positivity)) h.lo3
    (by positivity) (by positivity)

end FH.J8
#print axioms FH.J8.dim_core

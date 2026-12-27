/-
FH.W8_Size. Uniform bounds for volume change and the cost of
the two extra time intervals.
-/
import FH.W8_Pad
noncomputable section
namespace FH.W8
open FH
variable {R Q : Box} {P : Params} {k C : ℝ}

theorem vol (h : R.IsNearCube k) (hk : 0 ≤ k) (hs : k ≤ R.s) :
    |R.vol - R.s^3| ≤ 7*k*R.s^2 := by
  obtain ⟨_, a,b,c⟩ := h
  have s : 0 ≤ R.s := hk.trans hs
  have l : 0 ≤ R.len := R.hlen.le
  have y : (R.L2:ℝ) ≤ 2*R.s := by linarith [abs_le.mp b]
  have z : R.len ≤ 2*R.s := by linarith [abs_le.mp c]
  have f : |((R.L1:ℝ)-R.s) * R.L2 * R.len| ≤ k * (2*R.s) * (2*R.s) := by
    rw [abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) R.L2)]
    gcongr
  have g : |((R.L2:ℝ)-R.s) * R.s * R.len| ≤ k * R.s * (2*R.s) := by
    rw [abs_mul,abs_mul,abs_of_nonneg l,abs_of_nonneg s]
    gcongr
  have t : |(R.len-R.s) * R.s^2| ≤ k * R.s^2 := by
    rw [abs_mul,abs_of_nonneg (sq_nonneg R.s)]
    gcongr
  rw [Box.vol,abs_le]
  constructor <;> linarith [abs_le.mp f,abs_le.mp g,abs_le.mp t]

theorem vdiff (hQ : Q.IsCube) (h : R.IsNearCube (tol P.B)) (e : R.s = Q.s)
    (hs : 4*tol P.B ≤ Q.s) :
    |R.vol - Q.vol| ≤ 14 * tol P.B * Q.s^2 := by
  have b : (b₀:ℝ) / 2 ≤ tol P.B := by
    unfold tol; linarith [Nat.cast_nonneg (α := ℝ) P.B, Nat.cast_nonneg (α := ℝ) b₀]
  have k : 0 ≤ tol P.B := by unfold tol;positivity
  have t := vol h k (by linarith)
  have u : Q.IsNearCube (tol P.B) :=
    ⟨hQ.1,hQ.2.2.1.trans b,by rw [← hQ.2.1];exact hQ.2.2.1.trans b,by simpa [hQ.2.2.2] using k⟩
  rw [e] at t
  have y := vol u k (by linarith)
  rw [abs_le]
  constructor <;> linarith [abs_le.mp t,abs_le.mp y]

theorem fee_le (hp : |P.μ| ≤ C) (h : R.IsNearCube (tol P.B))
    (hs : 4*tol P.B ≤ R.s) :
    fee P R ≤ 4 * (8*(P.τ*C)+6) * R.s^2 := by
  have k : 0 ≤ tol P.B := by unfold tol;positivity
  have s : 0 ≤ R.s := by linarith
  have x : (R.L1:ℝ) ≤ 2*R.s := by linarith [abs_le.mp h.2.1]
  have y : (R.L2:ℝ) ≤ 2*R.s := by linarith [abs_le.mp h.2.2.1]
  have e : (R.sites.card:ℝ) = (R.L1:ℝ)*R.L2 := by simp [Box.sites]
  have t := P.hτ
  have u := (abs_nonneg _).trans hp
  rw [fee,e,abs_mul,abs_of_pos t]
  calc
    _ ≤ (8*(P.τ*C)+6) * (2*R.s*(2*R.s)) := by gcongr
    _ = _ := by ring

#print axioms vdiff
#print axioms fee_le
end FH.W8

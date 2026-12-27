import FH.S22_Decay
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.S22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.R22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Q R : Box}
    {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
    {A B C D L M N T K t s r α β γ σ κ δ ε : ℝ}
    {m n k j l d a b : ℕ} {x y z : Vec} {J : Vec → Vec} {p q : Pos} {S : Finset Pos}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {U : Ultrafilter Trial}
variable {ph : Phase} {X₀ v₀ : V3} {u ξ ρ η : ℝ} {W₀ : FH.QG.SH.Avg.Patch} {tile : Tile}

def unit (c : Case) : ℝ := c.a * c.D^2

theorem normalize {V : ℝ} (hc : 0 < c.D) (hu : 0 < u) (hd : 0 < d) (hv : 0 < V)
    (a b : ℕ) (M S E ε : ℝ) :
    M / u^3 * ((M22.stock c / d)^2 *
       (2*(((d:ℝ)*a*b)^2/V)*E + S*ε) / unit c ^ 2) =
    M * (u/c.D)⁻¹^3 *
       (2*(c.D^3/V)*(((a:ℝ)*b)/c.D^2)^2*E + (S/c.D^3)*(c.D/d)^2*ε) := by
  have h : 0 < c.a := amp_pos _ _ hc
  unfold M22.stock unit
  field_simp

theorem volume_bound (h : H22.Thick Q) : Q.s^3 / Q.vol ≤ 4 := by
  rw [div_le_iff₀ (volume_pos h),Box.vol,h.cube.2.2.2]
  have p := h.left.1
  have i := mul_le_mul h.left.2.1 h.right.2.1 (half_pos p).le (Nat.cast_nonneg _)
  linarith [mul_le_mul_of_nonneg_right i p.le]

theorem area_bound (wa : (a:ℝ) ≤ 2*(u/t)) (wb : (b:ℝ) ≤ 2*(u/t))
    (hu : 0 < u) (ht : 0 < t) (hd : 0 < D) :
    (((a:ℝ)*b)/D^2)^2 ≤ 16 * t⁻¹^4 * (u/D)^4 := by
  refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
    (mul_le_mul wa wb (by positivity) (by positivity)) (pow_nonneg hd.le 2)) 2).trans_eq ?_
  field_simp
  ring

#print axioms normalize
#print axioms volume_bound
#print axioms area_bound
end FH.S22

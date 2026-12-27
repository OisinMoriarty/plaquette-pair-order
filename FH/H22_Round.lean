import FH.H22_Band
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def unitSeg (j k : ℕ) := Set.Ico ((k:ℝ)/2^j) ((k+1:ℝ)/2^j)

theorem Axis.both (h : Axis D L) (j k : ℕ) {z p : ℝ} (q : p ∈ unitSeg j k)
    (a : k*(L/2^j) - (128*(j:ℝ)+9) ≤ z) (b : z ≤ (k+1:ℝ)*(L/2^j) + (128*(j:ℝ)+9)) :
    |z/L-p| ≤ gap D j / D := by
  apply h.gap_bound
  have l : 0 < L := by linarith [h.1,h.2.1]
  have y := mul_le_mul_of_nonneg_left q.1 l.le
  have w := mul_le_mul_of_nonneg_left q.2.le l.le
  simp only [div_eq_mul_inv] at a b y w ⊢
  rw [abs_le]
  constructor <;> linarith

theorem Axis.space {r : ℕ} {i o : ℤ} {up : Bool} (h : Axis D r)
    (a : (b₀:ℤ) ∣ i - o) (b : b₀ ∣ r) (hk : k < 2^j)
    (dx : t ∈ Set.Ico (xplane o up i (i+r) j k:ℝ) (xplane o up i (i+r) j (k+1):ℝ))
    (dc : s ∈ unitSeg j k) :
    |(t-((i:ℝ)-1/2))/r - s| ≤ gap D j / D := by
  have u := abs_le.mp (QF.xp_ideal o up i r a b j k hk.le)
  have v := abs_le.mp (QF.xp_ideal o up i r a b j (k+1) hk)
  rw [Nat.cast_add,Nat.cast_one] at v
  exact h.both j k dc (by linarith [dx.1]) (by linarith [dx.2])

theorem Thick.time (h : Thick Q) (dx : t ∈ ivlt Q j k)
    (dc : s ∈ unitSeg j k) :
    |(t-Q.t0)/Q.len - s| ≤ gap Q.s j / Q.s := by
  simp only [ivlt,Set.mem_Ico,tplane,Nat.cast_add,Nat.cast_one,div_eq_mul_inv] at dx
  apply h.clock.both j k dc <;> rw [div_eq_mul_inv] <;> linarith [(show (0:ℝ) ≤ j by positivity)]

#print axioms Axis.space
#print axioms Thick.time
end FH.H22

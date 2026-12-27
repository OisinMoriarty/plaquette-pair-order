import FH.H22_Position
import FH.QF_Out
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

def gap (D : ℝ) (j : ℕ) := 2*(128*(j:ℝ) + 9 + 2*D/2^j)

structure Thick (Q : Box) : Prop where
  cube : Q.IsCube
  size : 256 ≤ Q.s

def Axis (D L : ℝ) : Prop := 0 < D ∧ D/2 ≤ L ∧ L ≤ 2*D

theorem Thick.left (h : Thick Q) : Axis Q.s Q.L1 := by
  have a := h.cube.2.2.1
  norm_num [b₀] at a
  exact ⟨by linarith [h.size],by linarith [abs_le.mp a,h.size],
    by linarith [abs_le.mp a,h.size]⟩

theorem Thick.right (h : Thick Q) : Axis Q.s Q.L2 := by rw [←h.cube.2.1];exact h.left

theorem Thick.clock (h : Thick Q) : Axis Q.s Q.len := by
  rw [h.cube.2.2.2]
  exact ⟨by linarith [h.size],by linarith [h.size],by linarith [h.size]⟩

theorem Axis.gap_bound (h : Axis D L) (j : ℕ) {z p : ℝ}
    (r : |z - L*p| ≤ 128*(j:ℝ) + 9 + L/2^j) : |z/L - p| ≤ gap D j / D := by
  obtain ⟨l,m,a⟩ := h
  have b : 0 < L := by linarith
  rw [div_sub' b.ne',abs_div,abs_of_pos b]
  refine (div_le_div_of_nonneg_right r b.le).trans ?_
  calc
    _ ≤ (128*(j:ℝ)+9+2*D/2^j)/(D/2) := by gcongr
    _ = _ := by unfold gap;ring

theorem Axis.normal (h : Axis D L) (j : ℕ) {z p : ℝ}
    (r : |z-L*p| ≤ 9) : |z/L-p| ≤ gap D j / D := by
  have hp : 0 < L := by linarith [h.1,h.2.1]
  exact h.gap_bound j (r.trans (by linarith [(show 0 ≤ L/2^j by positivity),
    (show (0:ℝ) ≤ j by positivity)]))

#print axioms Axis.gap_bound
end FH.H22

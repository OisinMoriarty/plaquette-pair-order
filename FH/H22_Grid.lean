import FH.H22_Position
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

variable {i : Ix}

theorem band (h : panel Q j) : 1024*2^j ≤ Q.s := by
  exact (le_div_iff₀ (by positivity)).mp (V22.Fits.size h).big

theorem wide (h : panel Q j) :
    0 < (Q.L1:ℝ) ∧ Q.s/2 ≤ (Q.L1:ℝ) ∧ |(Q.L1:ℝ)-Q.s| ≤ 128 := by
  have v := (V22.Fits.cube h).2.2.1
  norm_num [b₀] at v
  have z := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)
  exact ⟨by linarith [(abs_le.mp v).1,band h],by linarith [(abs_le.mp v).1,band h],v⟩

theorem adjacent_axis (v : 0 < L) (p : D/2 ≤ L)
    (z : |L-D| ≤ 128) (s : 1024*2^j ≤ D) (a : k ≤ 2^j)
    (x : Span (D/2^j) t k) :
    |t/L - (k:ℝ)/2^j| ≤ 3 / 2^j := by
  have e := mul_le_mul_of_nonneg_right x.1 (by positivity : (0:ℝ)≤2^j)
  have f := mul_le_mul_of_nonneg_right x.2 (by positivity : (0:ℝ)≤2^j)
  have l : (k:ℝ) ≤ 2^j := by exact_mod_cast a
  have b := mul_le_mul_of_nonneg_left (abs_le.mp z).1 (Nat.cast_nonneg (α:=ℝ) k)
  have g := mul_le_mul_of_nonneg_left (abs_le.mp z).2 (Nat.cast_nonneg (α:=ℝ) k)
  field_simp at e f
  rw [abs_le]
  constructor <;> field_simp <;> linarith

#print axioms adjacent_axis
end FH.H22

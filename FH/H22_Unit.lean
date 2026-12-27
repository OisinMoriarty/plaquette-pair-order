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

variable {f : Vec → ℝ}

def coefficient (f : Vec → ℝ) (j : ℕ) (K : ℝ) (i : Ix) : Vec :=
  (3*K)⁻¹ • FHE.grad f (corner j i)

theorem unit_coeff (g : Nice (FHE.grad f) K) {i : Ix} (h : i ∈ boardN j) :
    n3 (coefficient f j K i) ≤ 1 := by
  have a := g.pos
  have b := g.size _ (corner_mem h)
  have s : n3 (FHE.grad f (corner j i)) ≤ 3*K := by
    rw [n3,Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [Fin.sum_univ_three]
    have y (o) := sq_le_sq.mpr ((b o).trans (le_abs_self K))
    nlinarith [y 0,y 1,y 2]
  rw [coefficient,KQ.n3_smul (by positivity),inv_mul_eq_div]
  exact (div_le_one (by positivity)).mpr s

def display (h : panel Q j) (g : Nice (FHE.grad f) K) : Boxes Ix where
  I := boardN j
  R := blocks Q j
  z := coefficient f j K
  b := 0
  sep := h.cut.sep
  small := by simp [n3]
  unit i hi := by rw [zero_add];exact unit_coeff g hi

theorem step_val (h : panel Q j) (g : Nice (FHE.grad f) K) {i : Ix}
    (m : i ∈ boardN j) (a : point x t ∈ region (blocks Q j i)) (o : Fin 3) :
    (3*K)*(display h g).val x t o = FHE.grad f (corner j i) o := by
  rw [(display h g).val_in x t (i:=i) m a]
  change (3*K)*(0 + coefficient f j K i) o = _
  rw [zero_add,coefficient,Pi.smul_apply,smul_eq_mul,←mul_assoc,
    mul_inv_cancel₀ (mul_pos (by norm_num) g.pos).ne',one_mul]

#print axioms step_val
end FH.H22

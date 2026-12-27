import FH.H22_Live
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

theorem prior_nu (h : FH.U.SPrior rk Y c) : |c.P.ν| ≤ 3+|Y.Cst| := by
  obtain ⟨-,_,_,hp,hd,_⟩ := h.par
  have u := hd.trans (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg c.Λ]))
  have ha := abs_nonneg Y.Cst
  have v := (h.std.2.1).trans
    ((mul_le_mul_of_nonneg_right (le_abs_self _) hp).trans
      (mul_le_of_le_one_right (abs_nonneg _) u))
  rw [sq_abs] at v
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (c.P.ν - 1 + 1),sq_nonneg (c.P.ν - 1 - 1)]

#print axioms prior_nu
end FH.H22

import FH.H22_Adjacent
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

theorem slope_delta (h : panel Q j) (x y : Site) (t : ℝ) (z : Vec) :
    Q.s * FHE.dot z (position Q y t - position Q x t) =
      (((y.1 - x.1:ℤ):ℝ) * (Q.s / Q.L1 * z 0) +
      ((y.2 - x.2:ℤ):ℝ) * (Q.s / Q.L1 * z 1)) := by
  simp [FHE.dot,Fin.sum_univ_three,position,←(V22.Fits.cube h).2.1]
  ring

theorem slope_estimate (h : panel Q j) (g : Nice (FHE.grad f) K) {Z : Vec}
    (hz : Z ∈ zone) (hx : x ∈ Q.sites) (ht : t ∈ Set.Ico Q.t0 Q.t1)
    (he : dist Z (position Q x t) ≤ 1/2^j) (o : Fin 3) :
    |Q.s / Q.L1 * FHE.grad f Z o - 3*K*(display h g).val x t o| ≤ K*(5/2^j) := by
  have hp := g.pos
  have w := (g.lip Z hz _ (position_mem hx ⟨ht.1,ht.2.le⟩) o).trans
    (mul_le_mul_of_nonneg_left he hp.le)
  have d := mul_le_mul (slope_error h) (g.size Z hz o) (abs_nonneg _) (by positivity)
  rw [←abs_mul,sub_mul,one_mul] at d
  refine (abs_sub_le _ (FHE.grad f Z o) _).trans ?_
  refine (add_le_add d ((abs_sub_le _ (FHE.grad f (position Q x t) o) _).trans
    (add_le_add w (field_error h g hx ht o)))).trans_eq ?_
  ring

#print axioms slope_delta
#print axioms slope_estimate
end FH.H22

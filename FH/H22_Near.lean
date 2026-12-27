import FH.H22_Unit
import FH.H22_Grid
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

theorem close_grid (h : panel Q j) {i : Ix} (m : i ∈ boardN j)
    (z : point x t ∈ region (blocks Q j i)) :
    dist (position Q x t) (corner j i) ≤ 3/2^j := by
  have a (o) : index i o ≤ 2^j := by
    rw [←V22.count]
    exact (idx m o).trans (Nat.le_succ _)
  have u := wide h
  have x₂ : (Q.L2:ℝ) = Q.L1 := by rw [← (V22.Fits.cube h).2.1]
  have x₃ : Q.len = Q.s := (V22.Fits.cube h).2.2.2
  rw [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro o
  rw [Real.norm_eq_abs,Pi.sub_apply,corner]
  have b := near h m z o
  fin_cases o
  · exact adjacent_axis u.1 u.2.1 u.2.2 (band h) (a 0) b
  · exact adjacent_axis (by rw [x₂];exact u.1) (by rw [x₂];exact u.2.1)
      (by rw [x₂];exact u.2.2) (band h) (a 1) b
  · exact adjacent_axis Q.hlen (by linarith [Q.hlen]) (by rw [x₃,sub_self,abs_zero];norm_num)
      (band h) (a 2) b

theorem field_error (h : panel Q j) (g : Nice (FHE.grad f) K) (hx : x ∈ Q.sites)
    (ht : t ∈ Set.Ico Q.t0 Q.t1) (o : Fin 3) :
    |FHE.grad f (position Q x t) o - (3*K)*(display h g).val x t o| ≤ K*(3/2^j) := by
  obtain ⟨i,m,z⟩ := h.cut.cov _ ((point_in x t).mpr ⟨hx,ht⟩)
  rw [step_val h g m z]
  exact (g.lip _ (position_mem hx ⟨ht.1,ht.2.le⟩) _ (corner_mem m) o).trans
    (mul_le_mul_of_nonneg_left (close_grid h m z) g.pos.le)

#print axioms field_error
end FH.H22

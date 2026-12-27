import FH.H22_Vertical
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

theorem vertical_le (p : FHE.Smooth f) (g : Nice (FHE.grad f) K)
    (h : Q.IsCube) (hx : x ∈ Q.sites) (a : s ∈ Set.Icc Q.t0 Q.t1)
    (b : t ∈ Set.Icc Q.t0 Q.t1) :
    |wallProbe Q f x t - wallProbe Q f x s| ≤ K*|t-s| := by
  rw [←grad_ftc h p,←Real.norm_eq_abs]
  refine intervalIntegral.norm_integral_le_of_norm_le_const ?_
  intro y hy
  rw [Real.norm_eq_abs]
  exact g.size _ (position_mem hx (Set.uIcc_subset_Icc a b (Set.uIoc_subset_uIcc hy))) 2

theorem Genuine.cap_error (h : Genuine rk c w fl) (r : FH.RankOk rk)
    (p : FHE.Smooth f) (g : Nice (FHE.grad f) K) :
    |actualWall c.P w.Q w.wall (wallProbe w.Q f) - rawWall c w (wallProbe w.Q f)| ≤
      w.wall.caps.length*(K*2) := by
  refine h.bill ?_
  intro i hi
  have z : capOf rk w.Q w.G i ∈ w.wall.acts := by
    have a : capOf rk w.Q w.G i ∈ capsOf rk w.Q w.G :=
      List.mem_map.mpr ⟨i,List.mem_filter.mpr
        ⟨List.mem_finRange _,decide_eq_true hi⟩,rfl⟩
    exact (List.mem_filter.mp (h.caps.mem_iff.mpr a)).1
  have a := inward_in hi
  have d := h.wall.1 _ z
  rw [valueAt,abs_sub_comm]
  exact (vertical_le p g h.cube.1 a.1 ⟨a.2.1.le,a.2.2.le⟩
    ⟨d.2.1.le,d.2.2.1.le⟩).trans
      (mul_le_mul_of_nonneg_left (inward_time h.graph.base (h.slots r hi)) g.pos.le)

#print axioms Genuine.cap_error
end FH.H22

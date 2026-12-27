import FH.H22_Cash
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

theorem Genuine.bill (h : Genuine rk c w fl)
    (u : ∀ e, Crossing w.Q w.G e →
      |valueAt φ (inward w.Q w.G e) - φ (inward w.Q w.G e).site (capOf rk w.Q w.G e).t| ≤ M) :
    |actualWall c.P w.Q w.wall φ - rawWall c w φ| ≤ w.wall.caps.length*M := by
  rw [h.cash,openEdge,capBill,←Finset.sum_filter,←Finset.sum_filter,←Finset.sum_sub_distrib,
    ←h.tally,←nsmul_eq_mul,←Finset.sum_const]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum ?_)
  intro e he
  have a := (Finset.mem_filter.mp he).2
  rw [open_value φ a,pulse,cap_dn h.graph.toGraphOk,inward_site,←mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (signed h.graph.toGraphOk e)).trans (u e a)

theorem Genuine.delta (h : Genuine rk c w fl) {a : Action} (ha : a ∈ w.wall.acts) :
    |(a.u.dn:ℝ)| ≤ 1 := by
  cases e : a.kind with
  | half => exact_mod_cast (h.wall.1 a ha).2.2.2.1 e |>.2.le
  | added =>
    have t : a ∈ w.wall.added := List.mem_filter.mpr ⟨ha,by simp [e]⟩
    rw [h.wall.2.1] at t;contradiction
  | cap =>
    have t : a ∈ w.wall.caps := List.mem_filter.mpr ⟨ha,by simp [e]⟩
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (h.caps.mem_iff.mp t)
    rw [cap_dn h.graph.toGraphOk]
    exact signed h.graph.toGraphOk _

#print axioms Genuine.bill
#print axioms Genuine.delta
end FH.H22

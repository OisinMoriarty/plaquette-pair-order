/-
Toll: the count of the marked cells of a presented graph, and the price that Hull.compare gives for
them. A cell is (site, floor of the clock), the cell whose cellTime contains the clock.
-/
import FH.Cut_Present
import FH.Marks_Incidence
open FH.C FH.PA FH.PB
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.R6.CN Classical
open FH.RiskH.Marked (countE Presents units)
variable {d J : ℕ} [NeZero d] [NeZero J]

/-- the cells of the units of a list -/
def cells (U : List Timed) : Finset Cell :=
  (U.flatMap fun u => u.us.map fun v => (v.x,⌊u.t⌋)).toFinset

theorem cells_mem {U : List Timed} {z : Cell} :
    z ∈ cells U ↔ ∃ u ∈ U, ∃ v ∈ u.us, (v.x,⌊u.t⌋) = z := by
  simp only [cells,List.mem_toFinset,List.mem_flatMap,List.mem_map]

/-- a set that misses the cells contains no unit of the list at its clock -/
theorem cells_off {U : List Timed} {X : Finset Cell} (h : Disjoint (cells U) X)
    {u : Timed} (hu : u ∈ U) {v : Unit1} (hv : v ∈ u.us) {j : ℤ} (hj : u.t ∈ cellTime j) :
    (v.x,j) ∉ X := by
  have e : ⌊u.t⌋ = j := Int.floor_eq_iff.2 ⟨hj.1,hj.2⟩
  exact Finset.disjoint_left.1 h (cells_mem.2 ⟨u,hu,v,hv,by rw [e]⟩)

/-- the cell of a node -/
def spot (Γ : FHG.Graph) (v : Fin Γ.N) : Cell := ((Γ.node v).site,⌊(Γ.node v).time⌋)

theorem cells_node {Q : Box} {Γ : FHG.Graph} {z : Cell} (h : z ∈ cells (units Q Γ)) :
    ∃ v, spot Γ v = z := by
  obtain ⟨u,hu,w,hw,rfl⟩ := cells_mem.1 h
  obtain ⟨v,-,hv⟩ := List.mem_filterMap.1 hu
  refine ⟨v,?_⟩
  unfold spot
  cases q : Γ.node v with
  | station => rw [q] at hv; cases hv
  | phys x t a a' s c =>
    rw [q] at hv
    obtain rfl := Option.some.inj hv
    obtain rfl := List.mem_singleton.1 hw
    rfl

theorem cells_edges (Q : Box) (Γ : FHG.Graph) (h : FHGR.U.NoIso Γ) :
    (cells (units Q Γ)).card ≤ 2*Γ.E := by
  have sub : cells (units Q Γ) ⊆ Finset.univ.biUnion fun e : Fin Γ.E =>
      {spot Γ (Γ.edge e).tl,spot Γ (Γ.edge e).hd} := by
    intro z hz
    obtain ⟨v,rfl⟩ := cells_node hz
    obtain ⟨e,he⟩ := h v
    exact Finset.mem_biUnion.2 ⟨e,Finset.mem_univ _,by rcases he with rfl|rfl <;> simp⟩
  refine (Finset.card_le_card sub).trans (Finset.card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _e : Fin Γ.E, (2:ℕ) := Finset.sum_le_sum fun _ _ => Finset.card_le_two
    _ = _ := by simp [mul_comm]

/-- **the count** -/
theorem cells_count {V : CbB d J} {G : Finset (MkB d J)} {Γ : FHG.Graph} (h : Presents V G Γ) :
    (cells (units V.1 Γ)).card ≤ 2*countE G :=
  (cells_edges V.1 Γ h.ok.noiso).trans (Nat.mul_le_mul_left 2 h.cnt)

/-- the price of Hull.compare is below the room in Above, with A = 0 -/
theorem cells_price {V : CbB d J} {G : Finset (MkB d J)} {Γ : FHG.Graph} (h : Presents V G Γ) :
    9/80*((cells (units V.1 Γ)).card:ℝ) ≤ (countE G:ℝ)/2 := by
  have a : ((cells (units V.1 Γ)).card:ℝ) ≤ 2*countE G := by exact_mod_cast cells_count h
  have b : (0:ℝ) ≤ countE G := Nat.cast_nonneg _
  linarith
end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.cells_count
#print axioms FH.RiskH.NP.Toll.cells_price
#print axioms FH.RiskH.NP.Toll.cells_off

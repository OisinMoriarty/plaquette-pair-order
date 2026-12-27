/-
Allocate each tested site-time pair to the dyadic member containing its site and time. The resulting requests cover all targets, including samples at a time boundary.
-/
import FH.DT_AnchorTargets
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Anchor
open Classical Net Oct Exam Inspect Squares
variable {m L i j k n a b : ℕ} [NeZero m] [NeZero L] {p : Pad} {t s : ℝ}
variable {x y : ZMod m} {u v : Spot} {h : THist} {c : Hues i} {P : Params}
variable {g : flatRoots m L i c → Bool} {z z' : Grid m L} {τ : ℝ}


def requests (t : ℝ) (g : flatRoots m L i c → Bool) (p : Pad) :=
  (Finset.range L).filter fun j =>
    p.box.t0 ≤ time m L t j ∧ time m L t j < p.box.t1 ∧
    ∃ z ∈ chosen g, ∃ u ∈ target i z.1, u.2.2 = j ∧ u ∈ span p (Finset.range L)

theorem under (a : j ∈ requests t g p) : j < L :=
  Finset.mem_range.1 (Finset.mem_filter.1 a).1

theorem live (a : j ∈ requests t g p) : p.box.t0 ≤ time m L t j ∧ time m L t j ≤ p.box.t1 :=
  ⟨(Finset.mem_filter.1 a).2.1,(Finset.mem_filter.1 a).2.2.1.le⟩

theorem covers (r : 3 ≤ i) (d : 2^i ≤ m) (ht : t ∈ Set.Ico 0 (dt m L))
    (g : flatRoots m L i c → Bool) :
    allTargets g ⊆ (mesh m i).biUnion (fun p => span p (requests t g p)) := by
  intro q hq
  obtain ⟨z,hz,k⟩ := Finset.mem_biUnion.1 hq
  obtain ⟨a,b,e⟩ := on_target.1 k
  have hl : q.2.2 < L := e.trans_lt z.1.2.val_lt
  let s := time m L t q.2.2
  have u : s ∈ Set.Ico 0 (m:ℝ) := in_time ht hl
  let y := (q.1,q.2.1,⌊s⌋₊)
  have hy : y ∈ space m :=
    space_mem.2 ⟨below r d a,below r d b,(Nat.floor_lt u.1).2 u.2⟩
  let p := pick m i (clear m i) y
  have hp : p ∈ mesh m i := pick_leaf hy
  have v : y ∈ region p := self_region y _
  obtain ⟨a₀,a₁,b₀',b₁,c₀,c₁⟩ := region_mem.1 v
  have f : q ∈ span p (Finset.range L) := inside.2 ⟨a₀,a₁,b₀',b₁,hl⟩
  have hc₀ : (p.T:ℝ) ≤ s :=
    (show (p.T:ℝ) ≤ ⌊s⌋₊ by exact_mod_cast c₀).trans (Nat.floor_le u.1)
  have hc₁ : s < (↑(p.T+p.side):ℝ) := (Nat.floor_lt u.1).1 c₁
  have j : q.2.2 ∈ requests t g p :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hl,hc₀,hc₁.trans_eq p.fin.symm,z,hz,q,k,rfl,f⟩
  exact Finset.mem_biUnion.2 ⟨p,hp,Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨a₀,a₁⟩,
    Finset.mem_product.2 ⟨Finset.mem_Ico.2 ⟨b₀',b₁⟩,j⟩⟩⟩

theorem area_credit (r : 3 ≤ i) (d : 2^i ≤ m) (ht : t ∈ Set.Ico 0 (dt m L))
    (g : flatRoots m L i c → Bool) :
    (size i:ℝ)^2 * tally g ≤ credit (mesh m i) Pad.box (requests t g) := by
  have k := (Finset.card_le_card (covers r d ht g)).trans Finset.card_biUnion_le
  have k' := (Nat.cast_le (α:=ℝ)).2 k
  rw [count r,Nat.cast_sum] at k'
  exact k'.trans_eq (Finset.sum_congr rfl fun p _ => volume p _)

end Anchor
end FH.DT
#print axioms FH.DT.Anchor.area_credit


/-
FH.Qt17_Slot. Every crossed cap lies in the precise cap-time set of (F12). Move times avoid that finite set on the support used for integration.
-/
import FH.Qt17_Prices
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Qt17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal

variable {L : List ℝ} {p q x y D u : ℝ} {P : Params} {Q R : Box}
  {fl : FreeList} {G : Graph} {rk : RankRule} {lam : Record}

theorem cap_mem (h : Room Q R) (g : U.GraphOk Q G) (hr : RankOk rk)
    (hx : B.Excl R) (hl : 1 < R.len) (low : Q.s/ratio P ≤ R.s)
    (hd : R.s ≤ Q.s) (n : narrow R G) :
    ∀ t ∈ BP.times rk R G, t ∈ capList P Q.s Q := by
  intro t mt
  obtain ⟨i,m,rfl⟩ := mem_times mt
  obtain ⟨b,r⟩ := (hr R G n).1 i m
  obtain ⟨a,e⟩ := (W.cap_ok g.toGraphOk g.base m r).2.2.2.2 hx hl
  rw [cap_slot] at a e
  have k := abs_le.mp (W.capTime_near R (base R G i) r)
  unfold η at k
  refine ⟨base R G i,R.s,rk R G i,if R.ph.rev then -1 else 1,?_,?_,low,hd,b,r,?_,rfl⟩
  · linarith [h.lo]
  · linarith [h.hi]
  · split <;> simp

theorem move_sorted (ht : StrictMono fl.2.1) : (moveTimes fl).Pairwise (· < ·) := by
  rw [GX8.times]
  exact List.pairwise_map.mpr (GX8.sorted ht)

theorem moves_off (hk : 0 < P.K) (hD : 0 < Q.s) (h : ∀ i, fl.2.1 i ∉ slots Q) :
    ∀ x ∈ moveTimes fl, x ∉ capList P Q.s Q := by
  intro x hx t
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact h i (GX8.caps hk hD t)

theorem have_prices (hk : 0 < P.K) (hD : 0 < Q.s)
    (ht : StrictMono fl.2.1) (h : ∀ i, fl.2.1 i ∉ slots Q) :
    ∃ f, Prices (qp P Q.s) (capList P Q.s Q) (moveTimes fl) f :=
  prices (Real.exp_pos _) (move_sorted ht) ((slots Q).finite_toSet.subset (GX8.caps hk hD))
    (moves_off hk hD h)

#print axioms cap_mem
#print axioms have_prices
end FH.Qt17

/-
All three geometric edge kinds are preserved by the parent chart.
-/
import FH.Charts_Time
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}

omit [NeZero J] in
theorem neighbour (hx : up V.1 x ∈ V.1.sites) (hy : up V.1 y ∈ V.1.sites)
    {b : Bool} (h : tp d (nbr (base x) b) = y) : adjacent (up V.1 x) (up V.1 y) := by
  have he : tp d (up V.1 x) = tp d (base x) := (up_tp _ _).trans (tp_val _).symm
  have hu : tp d (nbr (up V.1 x) b) = tp d (up V.1 y) := by
    rw [up_tp,← h]
    exact tp_red.mpr (FH.R4.red_nbr (tp_red.mp he) b)
  have hm := nbr_base (V:=V) (b:=b) hx (by rw [hu]; exact plain_in hy)
  rw [← tp_injOn V.1 (width V).1.le (width V).2.1.le hm hy hu]
  cases b <;> simp [adjacent,nbr]

omit [NeZero J] in
theorem up_adjacent (hx : up V.1 x ∈ V.1.sites) (hy : up V.1 y ∈ V.1.sites)
    (h : nbS d x y) : adjacent (up V.1 x) (up V.1 y) := by
  have rev {a b : Site} (he : adjacent a b) : adjacent b a := by unfold adjacent at *;omega
  rcases h with he|he|he|he
  · exact neighbour hx hy (b:=true) he
  · exact rev (neighbour hy hx (b:=true) he)
  · exact neighbour hx hy (b:=false) he
  · exact rev (neighbour hy hx (b:=false) he)

def endAt (Q : Box) (m : MkB d J) : Site × ℝ := ((lift Q m).site,(lift Q m).time)

theorem links (h : Link d J p q) : Live p ∧ Live q := by
  cases h <;> exact ⟨rfl,rfl⟩

theorem edgeKind (h : Link d J p q) (hp : (lift V.1 p).In V.1) (hq : (lift V.1 q).In V.1) :
    FHG.EdgeKind (endAt V.1 p) (endAt V.1 q) := by
  cases h with
  | spoke x t a b s χ =>
    refine .inr (.inr ⟨rfl,.inl ?_⟩)
    rcases spoke_time (V:=V) (t:=t.1) χ hp.2 hq.2 with h|h
    · exact .inl (congrArg Int.cast h)
    · exact .inr (congrArg Int.cast h)
  | cross x y j h =>
    exact .inl ⟨up_adjacent (V:=V) hp.1 hq.1 h,rfl,tick V.1 j,rfl⟩
  | rise x j =>
    exact .inr (.inl ⟨rfl,tick V.1 j,.inl ⟨rfl,step_time (V:=V) (j:=j) hp.2 hq.2⟩⟩)

omit [NeZero d] [NeZero J] in
theorem clean_end (Q : Box) (m : MkB d J) :
    FHGR.U.EndH (lift Q m) (endAt Q m) := by cases m <;> rfl
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.edgeKind


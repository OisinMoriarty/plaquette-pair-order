/-
FH.BP_Cross. Every full edge and every free move crosses only for a small fraction of placements.
-/
import FH.BP_Column
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.BP
open FH FH.U
local notation "er" => ENNReal.ofReal

variable {u : ℝ} {Q : Box} {G : Graph}

theorem same_site (hu : 0 < u) (ph : Phase) (z : V3) {x y : Site}
    (h : |x.1-y.1| ≤ 1) (k : |x.2-y.2| ≤ 1) :
    Cover u (16384/u) (fun v => x ∈ (cand ph z u v).sites ↔ y ∈ (cand ph z u v).sites) := by
  have a := same_column hu .h z.1 ph.o.1 ph.up1 h
  have b := same_column hu .v z.2.1 ph.o.2 ph.up2 k
  have p := a.both b
  rw [← add_div,show (8192:ℝ)+8192=16384 by norm_num] at p
  refine p.weaken ?_
  intro v _ t
  rw [site_iff,site_iff]
  exact and_congr t.1 t.2

theorem same_time (hu : 0 < u) (ph : Phase) (z : V3) {x y : ℝ} (h : |x-y| ≤ 4) :
    Cover u (8192/u) (fun v =>
      let R := cand ph z u v
      (R.t0 < x ∧ x < R.t1) ↔ (R.t0 < y ∧ y < R.t1)) := by
  have a := apart hu .t x (z.2.2-u/2) (s:=fun v => (cand ph z u v).t0) fun v => by
    simp only [cand,coord];ring_nf;norm_num
  have b := apart hu .t x (z.2.2+u/2) (s:=fun v => (cand ph z u v).t1) fun v => by
    simp only [Box.t1,cand,coord,if_pos hu];ring_nf;norm_num
  have p := a.both b
  rw [← add_div,show (4096:ℝ)+4096=8192 by norm_num] at p
  exact p.weaken fun _ _ t => and_congr (same_side h t.1).2.2 (same_side h t.2).2.1

theorem miss_edge (hu : 0 < u) (ph : Phase) (z : V3) (g : FH.GraphOk Q G) (i : Fin G.E) :
    Cover u (24576/u) (fun v => ¬ Crossing (cand ph z u v) G i) := by
  obtain ⟨a,b,t⟩ := ends_close g i
  have p := (same_site hu ph z a b).both (same_time hu ph z t)
  rw [← add_div,show (16384:ℝ)+8192=24576 by norm_num] at p
  exact p.weaken fun _ _ e f => f (and_congr e.1 e.2)

theorem miss_event (hu : 0 < u) (ph : Phase) (z : V3) (t : ℝ) (ev : FreeEvent) :
    Cover u (24576/u) (fun v => ¬ hit (cand ph z u v) t ev) := by
  cases ev with
  | pin =>
    have a : Cover u 0 (fun _ => True) := by simpa [Cover,bad] using Bound.zero u
    exact (a.raise (by positivity)).weaken fun _ _ _ e => e.2
  | move x hor a b a' b' =>
    have p := same_site hu ph z (x:=x) (y:=nbr x hor)
      (by cases hor <;> simp [nbr]) (by cases hor <;> simp [nbr])
    refine (p.raise (div_le_div_of_nonneg_right (by norm_num) hu.le)).weaken ?_
    exact fun _ _ k e => e.2 k
#print axioms miss_edge
#print axioms miss_event
end FH.BP

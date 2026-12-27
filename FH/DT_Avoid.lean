/-
A cell meeting no strict interior plane has constant multiplicity throughout its half-open interval. All other cells are charged to a union of short strips.
-/
import FH.DT_Slices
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

namespace Oct
open Classical
open Partition
variable {m i j k n a : ℕ} {u v : Spot} {p r : Pad} {G : Pad → Prop} {σ C : ℝ}

open Net
variable {M L : ℕ} [NeZero M] [NeZero L] {w x y : ZMod M} {r d : ℕ}
variable {l : ℤ} {s t f : ℝ}

variable {c : Ink i} {H : Finset ℝ} {A W : ℕ} {z : ℝ}

def Avoid (H : Finset ℝ) (A W : ℕ) : Prop :=
  ∀ e ∈ H, e ≤ A ∨ (A:ℝ)+W ≤ e

theorem Avoid.le (g : Avoid H A W) (hz : z ∈ H) {b d : ℝ}
    (hb : (A:ℝ) ≤ b ∧ b < (A:ℝ)+W) (hd : (A:ℝ) ≤ d ∧ d < (A:ℝ)+W) :
    z ≤ b ↔ z ≤ d := by
  rcases g z hz with h|h
  · exact iff_of_true (h.trans hb.1) (h.trans hd.1)
  · exact iff_of_false (hb.2.trans_le h).not_ge (hd.2.trans_le h).not_ge

theorem hits_flat (u : Frame m M i t f) (hr : r ≤ 4*2^i)
    (hx : ink i x = c) (g : Avoid (planes m M i t f r c) A W)
    (e : A + W ≤ m) (a : (A:ℝ) ≤ s ∧ s < (A:ℝ)+W) :
    hits x (indexA M t f s) r = hits x (indexA M t f A) r := by
  have a0 : 0 ≤ (A:ℝ) := Nat.cast_nonneg _
  have lt : (A:ℝ)+W ≤ m := by exact_mod_cast e
  have b := lt_of_le_of_lt a.1 a.2
  rw [← win_eq u ⟨a0.trans a.1,a.2.trans_le lt⟩ hr,
      ← win_eq u ⟨a0,b.trans_le lt⟩ hr]
  congr 1
  refine Finset.filter_congr fun k hk => ?_
  obtain ⟨h1,h2⟩ := edge_planes hx (Finset.mem_range.1 hk) m r t f
  exact and_congr (g.le h1 a ⟨le_rfl,b⟩)
    (by simpa only [not_le] using not_congr (g.le h2 a ⟨le_rfl,b⟩))

def near (m W : ℕ) (H : Finset ℝ) : Finset ℕ :=
  H.biUnion fun z => portion m (z-W) (2*W)

theorem near_bound (m : ℕ) (H : Finset ℝ) (w : 1 ≤ W) :
    (near m W H).card ≤ H.card * (3*W) := by
  refine Finset.card_biUnion_le.trans ?_
  exact (Finset.sum_le_sum (s:=H) (fun z _ => (portion_card m (z-W) (2*W)).trans
    (show 2*W+1 ≤ 3*W by omega))).trans_eq (by simp)

theorem avoid_of_far (h : n < m) (l : A ≤ n) (r : n < A+W)
    (hf : n ∉ near m W H) : Avoid H A W := by
  intro e he
  by_contra! q
  apply hf
  refine Finset.mem_biUnion.2 ⟨e,he,Finset.mem_filter.2 ⟨Finset.mem_range.2 h,?_⟩⟩
  have a : (A:ℝ) ≤ n := by exact_mod_cast l
  have b : (n:ℝ) < A+(W:ℝ) := by exact_mod_cast r
  push_cast
  constructor <;> linarith

theorem avoid_fits (h : n < m) (l : A ≤ n)
    (hm : (m:ℝ) ∈ H) (g : Avoid H A W) : A+W ≤ m := by
  have a : (A:ℝ) < m := by exact_mod_cast l.trans_lt h
  exact_mod_cast (g _ hm).resolve_left a.not_ge

def clean (E F H : Finset ℝ) (p : Pad) : Prop :=
  Avoid E p.X p.side ∧ Avoid F p.Y p.side ∧ Avoid H p.T p.side

theorem clean_point {E F : Finset ℝ} (e : (m:ℝ) ∈ E) (f : (m:ℝ) ∈ F)
    (h : (m:ℝ) ∈ H) (a : u ∈ space m) (b : u ∉ bad m j (clean E F H)) :
    clean E F H (cell u j) := by
  by_contra y
  exact b (Finset.mem_filter.2 ⟨a,fun v => y v.2⟩)

theorem bad_near {E F : Finset ℝ} (e : (m:ℝ) ∈ E) (f : (m:ℝ) ∈ F) (h : (m:ℝ) ∈ H)
    (b : u ∈ bad m j (clean E F H)) :
    u.1 ∈ near m (2^j) E ∨ u.2.1 ∈ near m (2^j) F ∨ u.2.2 ∈ near m (2^j) H := by
  obtain ⟨a,v⟩ := Finset.mem_filter.1 b
  obtain ⟨q1,q2,q3⟩ := space_mem.1 a
  obtain ⟨x1,x2,y1,y2,t1,t2⟩ := region_mem.1 (self_region u j)
  by_contra! k
  have ax := avoid_of_far q1 x1 x2 k.1
  have ay := avoid_of_far q2 y1 y2 k.2.1
  have at' := avoid_of_far q3 t1 t2 k.2.2
  exact v ⟨⟨avoid_fits q1 x1 e ax,avoid_fits q2 y1 f ay,avoid_fits q3 t1 h at'⟩,
    ax,ay,at'⟩

end Oct
end FH.DT
#print axioms FH.DT.Oct.hits_flat
#print axioms FH.DT.Oct.bad_near


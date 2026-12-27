/-
FH.Sv17_Near. The origin of a crossing action is within one lattice step, for either direction of transport.
-/
import FH.Sv17_Scarce
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sv17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q R : Box} {T : Tile} {a : Action} {fl : FreeList} {G : Graph}
    {rk : RankRule} {u D B : ℝ} {j : ℕ} {c : Case} {w : Wit} {z : Cell}

def close (x y : ℤ) := x-1 ≤ y ∧ y ≤ x+1

theorem nearby (x y v : Site) (b : Bool)
    (h : y = x ∨ y = nbr x b) (k : v = x ∨ v = nbr x b) :
    close y.1 v.1 ∧ close y.2 v.2 := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> cases b <;>
    simp [close,nbr] <;> omega

theorem near (i : Fin fl.1) (h : a ∈ piece R fl i) :
    move fl i ∧ a.t = fl.2.1 i ∧ close a.u.x.1 (cell fl i).1.1 ∧ close a.u.x.2 (cell fl i).1.2 := by
  unfold cell move
  unfold piece at h
  cases e : fl.2.2 i with
  | pin => simp [oneHalf,e] at h
  | move x b p q p' q' =>
    have k : a.t = fl.2.1 i ∧ (a.u.x = x ∨ a.u.x = nbr x b) := by
      rw [e] at h
      simp only [oneHalf] at h
      split_ifs at h <;> simp only [List.mem_singleton,List.not_mem_nil] at h <;>
        first | contradiction | (subst a; simp)
    refine ⟨rfl,k.1,nearby x _ _ b k.2 ?_⟩
    by_cases g : p'.n < p.n <;> simp [moveOrigin,g]

def norm (x : ℤ) := Finset.Icc (x-1) (x+1)
def band (A B : ℤ) := Finset.Icc (A-1) (B+1)
def clock (R : Box) (T : Tile) :=
  Finset.Icc ⌊tplane R T.j T.k2⌋ ⌊tplane R T.j (T.k2 + 1)⌋

def fringe (o : ℤ) (up : Bool) (lo : ℤ) (L : ℕ) (T : Tile) :=
  band (xplane o up lo (lo + L) T.j T.k1) (xplane o up lo (lo + L) T.j (T.k1 + 1))

def strip (R : Box) (T : Tile) : Finset Cell :=
  let s := fringe R.ph.o.1 R.ph.up1 R.x1 R.L1 T
  let t := fringe R.ph.o.2 R.ph.up2 R.x2 R.L2 T
  let r := clock R T
  match T.f with
  | .x1lo => (norm R.x1 ×ˢ t) ×ˢ r
  | .x1hi => (norm (R.x1 + R.L1 - 1) ×ˢ t) ×ˢ r
  | .x2lo => (s ×ˢ norm R.x2) ×ˢ r
  | .x2hi => (s ×ˢ norm (R.x2 + R.L2 - 1)) ×ˢ r
  | .tlo | .thi => ∅

theorem in_band {A B x y : ℤ} (h : close x y)
    (m : (x:ℝ) ∈ Set.Ico (A:ℝ) (B:ℝ)) : y ∈ band A B := by
  have a : A ≤ x := by exact_mod_cast m.1
  have b : x < B := by exact_mod_cast m.2
  exact Finset.mem_Icc.mpr ⟨(sub_le_sub_right a _).trans h.1,h.2.trans (by omega)⟩

theorem in_clock {t : ℝ} (h : t ∈ ivlt R T.j T.k2) : ⌊t⌋ ∈ clock R T :=
  Finset.mem_Icc.mpr ⟨Int.floor_mono h.1,Int.floor_mono h.2.le⟩

#print axioms near
end FH.Sv17

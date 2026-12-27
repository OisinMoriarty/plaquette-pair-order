/- A single explicit finite set covers all events reached from any tested checkerboard. -/
import FH.I17_Cloud
import FH.I17_Full
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r K : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}

def obstacles (W : Wit) (n : ℕ) (fl : FreeList) :=
  fullMarks W.Q W.G ∪ (bad n fl).image (center fl)

def affected (W : Wit) (n : ℕ) (fl : FreeList) :=
  bad n fl ∪ (obstacles W n fl).biUnion (cloud n fl)

theorem affected_card (hn : 0 < n) :
    (affected W n fl).card ≤
      2400*n^15 * (nFull W.Q W.G + (nPins fl + (extras n fl).card)) := by
  have h₁ : (obstacles W n fl).card ≤ 2*nFull W.Q W.G + (nPins fl + (extras n fl).card) :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add (marks_card _ _)
      (Finset.card_image_le.trans (bad_le n fl)))
  have h₂ := Finset.card_biUnion_le_card_mul (obstacles W n fl) (cloud n fl)
    (1183*n^15) fun z _ => cloud_card hn fl z
  refine (Finset.card_union_le _ _).trans ((Nat.add_le_add (bad_le n fl)
    (h₂.trans (Nat.mul_le_mul_right _ h₁))).trans ?_)
  have x := show 1 ≤ n^15 from pow_pos hn _
  nlinarith only [Nat.mul_le_mul_right (nPins fl + (extras n fl).card) x,
    Nat.zero_le (n^15*nFull W.Q W.G),Nat.zero_le (n^15*(nPins fl + (extras n fl).card))]

theorem affected_of_seed (h : FH.U.WitOk rk W c Cb)
    (seeded : seed n x t u (presG W.Q W.wall W.G) fl)
    (inside : ∀ y, Near x y (reach n) → ∀ s, t < s → s ≤ u →
      W.Q.deep ((y.1:ℝ),y.2,s) 20)
    (span : u ≤ t + 2 * (n:ℝ)^2)
    (i : Fin fl.1) (ti : t < fl.2.1 i) (ui : fl.2.1 i ≤ u) (e : x = anchor (fl.2.2 i)) :
    i ∈ affected W n fl := by
  by_cases g : normal n fl i
  swap
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,g⟩)
  subst x
  have add (m : Mark) (hm : m ∈ obstacles W n fl) (mt : t < m.2) (mu : m.2 ≤ u)
      (hv : Near (anchor (fl.2.2 i)) m.1 (reach n)) : i ∈ affected W n fl :=
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨m,hm,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,g,hv.symm,
        abs_le.mpr (by simp only [center];constructor <;> linarith)⟩⟩)
  rcases seeded with ⟨a,ha,at₁,at₂,b,hb,r⟩|⟨j,hj,uj,r,z⟩
  · have m := prescribed_mark h ha hb (inside _ r _ at₁ at₂)
    exact add (b.x,a.t) (Finset.mem_union_left _ m) at₁ at₂ r
  exact add (center fl j) (Finset.mem_union_right _
    (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,z⟩))) hj uj r

#print axioms affected_card
#print axioms affected_of_seed
end FH.I17

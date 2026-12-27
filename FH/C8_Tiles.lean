/-
The core tile indexing is a finite set of pairs. Transport the entire set to retain multiplicities in every core test.
-/
import FH.C8_Invariance
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open FH.QG.SH.B
variable {z : Site} {j : ℤ} {W : Box} {r : Record} {d : CoreDatum} {ts : Fin d.n → ℝ}
  {v : V3_D} {a ω : ℝ} {hk : 5 ≤ k}


open Classical
abbrev Patch := ℕ × ℕ × ℕ × Face
def patches (k : ℕ) : Finset Patch :=
  (range (2^k) ×ˢ range (2^k) ×ˢ range (2^k) ×ˢ univ).filter (· ∈ corePatch k)
def patchBox (V : Box) (k : ℕ) (q : Patch) := subBox V k q.1 q.2.1 q.2.2.1

theorem core_mem {p : Box × Tile} : p ∈ coreTiles P V k ↔
    ∃ q ∈ patches k, p.1 = patchBox V k q ∧ p.2 ∈ allTiles P.B p.1 ∧ p.2.f = q.2.2.2 := by
  constructor
  · intro h
    obtain ⟨q,m,hm⟩ := mem_biUnion.mp h
    obtain ⟨T,hT,rfl⟩ := mem_image.mp hm
    exact ⟨q,m,rfl,mem_filter.mp hT⟩
  · rintro ⟨q,hq,a,b,hf⟩
    apply mem_biUnion.mpr
    refine ⟨q,hq,mem_image.mpr ⟨p.2,mem_filter.mpr ⟨?_,hf⟩,?_⟩⟩
    · rw [a] at b;exact b
    · exact Prod.ext a.symm rfl

theorem Place.eq (h : Place V W z j) : W = moved V z j := by
  cases W
  simp only [moved,Box.mk.injEq]
  exact ⟨h.x1,h.x2,h.L1,h.L2,h.t0,h.len,h.s,h.ph⟩

theorem moved_place (V : Box) (j : ℤ) (h₁ : (b₀:ℤ) ∣ z.1) (h₂ : (b₀:ℤ) ∣ z.2) :
    Place V (moved V z j) z j := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,h₁,h₂⟩,rfl⟩

def push (z : Site) (j : ℤ) (p : Box × Tile) : Box × Tile := (moved p.1 z j,p.2)
theorem push_inj (z : Site) (j : ℤ) : Function.Injective (push z j) := by
  have e : Function.LeftInverse (push (-z) (-j)) (push z j) := by
    intro p; simp [push,moved]
  exact e.injective

theorem Place.tiles (h : Place V W z j) (P : Params) (k : ℕ) :
    coreTiles P W k = (coreTiles P V k).image (push z j) := by
  have hp (q : Patch) : patchBox W k q = moved (patchBox V k q) z j := (h.sub k _ _ _).eq
  ext p
  constructor
  · intro m
    obtain ⟨q,hq,eq,mt,hf⟩ := core_mem.mp m
    refine mem_image.mpr ⟨(patchBox V k q,p.2), core_mem.mpr ⟨q,hq,rfl,?_,hf⟩,
      Prod.ext ((eq.trans (hp q)).symm) rfl⟩
    rw [eq,hp] at mt
    exact mt
  · intro m
    obtain ⟨p,mp,rfl⟩ := mem_image.mp m
    obtain ⟨q,hq,eq,mt,hf⟩ := core_mem.mp mp
    exact core_mem.mpr ⟨q,hq,by rw [hp,← eq];rfl,mt,hf⟩

theorem Place.sum {E : Type} [AddCommMonoid E] (h : Place V W z j)
    (P : Params) (k : ℕ) (u v : Box × Tile → E) (huv : ∀ p, u (push z j p) = v p) :
    ∑ p ∈ coreTiles P W k, u p = ∑ p ∈ coreTiles P V k, v p := by
  rw [h.tiles P k,sum_image (push_inj z j).injOn]
  exact sum_congr rfl fun p _ => huv p

theorem Place.fsum {E : Type} [AddCommMonoid E] (h : Place V W z j)
    (P : Params) (k : ℕ) (f g : Box × Tile → Prop) [DecidablePred f] [DecidablePred g]
    (u v : Box × Tile → E) (hfg : ∀ p, f (push z j p) ↔ g p) (huv : ∀ p, u (push z j p) = v p) :
    ∑ p ∈ (coreTiles P W k).filter f, u p = ∑ p ∈ (coreTiles P V k).filter g, v p := by
  rw [sum_filter,sum_filter]
  refine h.sum P k _ _ ?_
  intro p
  simp only [hfg p,huv p]

end FH.C8
#print axioms FH.C8.Place.tiles

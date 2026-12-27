/-
A checkerboard on the original torus patch implies a checkerboard throughout every base touched by the selected inner square, including wrapped patches.
-/
import FH.DT_AnchorRequests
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


def localise (i : ℕ) (z : Grid m L) (x : Site) : Site :=
  (x.1-offset i z.1.1, x.2-offset i z.1.2)

theorem local_adj (i : ℕ) (z : Grid m L) {a b : Site} (h : adjacent a b) :
    adjacent (localise i z a) (localise i z b) := by
  simp only [localise,adjacent,sub_sub_sub_cancel_right]
  exact h

theorem local_word (i : ℕ) (z : Grid m L) (h : THist) (t : ℝ) {a : Site}
    (ha : a ∈ (FHG.tbox m m).sites) :
    localWord m L t h z (localise i z a) = h.word m (time m L t z.2.val) a := by
  have e : z.1 + coord m (localise i z a) = coord m a := by
    ext <;> simp [localise,coord,offset_coord]
  rw [localWord,e,origin_coord,bx_red ha]

theorem contains (r : 3 ≤ i) (q : p ∈ mesh m i) (h : u ∈ target i z)
    (k : u ∈ span p (Finset.range L)) {a : Site} (ha : a ∈ p.box.sites) :
    localise i z a ∈ patch i := by
  obtain ⟨f,g,_⟩ := on_target.1 h
  obtain ⟨a₀,a₁,b₀',b₁,_⟩ := inside.1 k
  obtain ⟨⟨c,d⟩,e,l⟩ := mem_s.1 ha
  exact Finset.mem_product.2
    ⟨Finset.mem_Ico.2 (deep r f a₀ a₁ (small r q) c d),
      Finset.mem_Ico.2 (deep r g b₀' b₁ (small r q) e l)⟩

theorem carries (hm : 2 ≤ m) (r : 3 ≤ i) (q : p ∈ mesh m i) (h : u ∈ target i z)
    (k : u ∈ span p (Finset.range L)) {w : THist}
    (a : frozen (patch i) (localWord m L t w z)) :
    frozen p.box.sites (w.word m (time m L t z.2.val)) := by
  have b := (leaf_allow q).1.sub_box hm
  constructor
  · intro x hx
    rw [← local_word i z w t (b.1 hx)]
    exact a.1 _ (contains r q h k hx)
  intro x hx y hy hxy
  rw [← local_word i z w t (b.1 hx),← local_word i z w t (b.1 hy)]
  exact a.2 _ (contains r q h k hx) _ (contains r q h k hy) (local_adj _ _ hxy)

end Anchor
end FH.DT
#print axioms FH.DT.Anchor.carries


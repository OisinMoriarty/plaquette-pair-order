/-
The selected torus indicator is measurable and forces a legal schedule on the adaptive cover.
-/
import FH.DT_AnchorTranslate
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


def filterMass (t : ℝ) (g : flatRoots m L i c → Bool) (h : THist) : ℝ≥0∞ :=
  if ∀ x, g x = true → locks m L i t c h x = true then 1 else 0

theorem seen_filter (t : ℝ) (g : flatRoots m L i c → Bool) : HM (filterMass t g) :=
  ((seen_locks m L i t c).use (fun v => if ∀ x, g x = true → v x = true
    then (1:ℝ≥0∞) else 0)).out

theorem force (hm : 2 ≤ m) (r : 3 ≤ i) (q : p ∈ mesh m i)
    (k : filterMass t g h ≠ 0) (a : j ∈ requests t g p) :
    frozen p.box.sites (h.word m (time m L t j)) := by
  obtain ⟨z,hz,u,hq,hj,v⟩ := (Finset.mem_filter.1 a).2.2.2
  have f : locks m L i t c h z = true := by
    by_cases b : ∀ x, g x = true → locks m L i t c h x = true
    · exact b z (Finset.mem_filter.1 hz).2
    exact False.elim (k (if_neg b))
  have w : frozen (patch i) (localWord m L t h z.1) := by
    simpa [locks,chip] using f
  rw [← hj,(on_target.1 hq).2.2]
  exact carries hm r q hq v w

def borders (m L : ℕ) (τ t : ℝ) := walls m ∪ blind m τ (time m L t) L

theorem division (hm : 2 ≤ m) (i : ℕ) (τ t : ℝ) :
    Dv (mesh m i) Pad.box (FHG.tbox m m) (borders m L τ t) :=
  Oct.divide hm _ _ (((Finset.finite_toSet _).image _).union (finite_blind ..))
    Set.subset_union_left

theorem regular (h : L ≤ m) (t : ℝ) : Spaced (time m L t) := by
  have a : 1 ≤ dt m L := by
    unfold dt
    rw [le_div_iff₀ (by exact_mod_cast NeZero.pos L),one_mul]
    exact_mod_cast h
  intro j k v
  have u : (0:ℝ) ≤ k-(j:ℝ) := sub_nonneg.2 (by exact_mod_cast v)
  unfold time
  linarith only [le_mul_of_one_le_right u a]

theorem scheduled (hm : 2 ≤ m) (r : 3 ≤ i) (d : 2^i ≤ m) (hl : L ≤ m)
    (τ t : ℝ) (g : flatRoots m L i c → Bool) :
    Schedule m L τ (borders m L τ t) (mesh m i) Pad.box
      (time m L t) (requests t g) (filterMass t g) :=
  ⟨Set.subset_union_right,regular hl t,fun _ h => thin r d h,fun _ h => domains h,
    fun _ _ _ h => under h,fun _ _ _ h => live h,fun h => by unfold filterMass; split <;> simp,
    fun _ h _ a _ b => force hm r a h b⟩

end Anchor
end FH.DT
#print axioms FH.DT.Anchor.scheduled


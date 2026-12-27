/-
At most seven refined cells can certify the presence of an ordinary cell in a hull.
-/
import FH.CY_QFibre
import FH.Marks_Erase
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

variable {f : Finset (Pl d × Fin J) → ℝ} {H : FHG.THist} {Φ : FHG.MPot}

open FHG (V3)
variable {a : V3} {R S : ℝ} {C : Finset (RC d J)}

variable {P : Params} {hor : Bool} {g : ℝ} {c : Cst} {R₀ : ℝ} {i : ℕ}
  {U : Pot (pmC d J P hor)} {ω : HB d J} {G : Finset (MkB d J)} {Y₀ : Fld}

def starCells (v : Pl d × Fin J) : Finset (RC d J) :=
  insert (v,none) ((Finset.univ.image fun k : Fin 3 => (v,some k)) ∪
    Finset.univ.image fun k : Fin 3 =>
      (Function.invFun (fun x : Pl d × Fin J => nxt x k) v,some k))

theorem star_size (v : Pl d × Fin J) : (starCells v).card ≤ 7 := by
  unfold starCells
  refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)) _
      |>.trans ?_)
  simp

theorem meet_star (h : v ∈ hul C) : ¬Disjoint C (starCells v) := by
  apply Finset.not_disjoint_iff.mpr
  rcases (Finset.mem_filter.mp h).2 with h|⟨k,h|⟨z,rfl,hz⟩⟩
  · exact ⟨_,h,Finset.mem_insert_self _ _⟩
  · exact ⟨_,h,Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_univ k)))⟩
  have hi : Function.Injective (fun z : Pl d × Fin J => nxt z k) := FH.PC.nxt_inj d J k
  exact ⟨_,hz,Finset.mem_insert_of_mem (Finset.mem_union_right _
    (Finset.mem_image.mpr ⟨k,Finset.mem_univ _,Prod.ext
      (Function.leftInverse_invFun hi z) rfl⟩))⟩

theorem class_guard (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ i U)
    (hp : PotOkC agB c R₀ i U) (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (v : Pl d × Fin J) (ω : HB d J) (G : Finset (MkB d J)) :
    ∃ b : U.ι → ℝ, (∀ a, 0 ≤ b a) ∧ Summable b ∧
      (∀ a, v ∈ hul (d:=d) (J:=J) (U.sup a) → ‖U.val a ω G Y₀‖ ≤ b a) ∧
      ∑' a, b a ≤ 7 * (c.C4 / R₀ * 2) := by
  obtain ⟨b,b0,b1,b2,b3⟩ := FH.R6.maj hc h1 hU (fun a => (hp a).1) (starCells v)
    (fun _ => 1) (fun _ => zero_le_one)
  refine ⟨b,b0,b2,?_,b3.trans ?_⟩
  · intro a ha
    obtain ⟨h₃,h₄⟩ := b1 a (meet_star ha)
    rw [h₄,one_mul]
    exact FH.R6.toR h₃ (hy.trans (FH.R6.del_mon hc h1 (hp a).1)) _ _
  simp only [one_mul]
  refine (mul_le_mul_of_nonneg_left (FH.R6.CN.Sj_small hc h1 i) (Nat.cast_nonneg _)).trans ?_
  have h4 : 1 ≤ c.C4 := hc.pos.2.2.2.2
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast star_size v) (by positivity)

#print axioms class_guard
end FH.CY.GT

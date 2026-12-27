/-
Counting all copies of the prescribed marker cells, with winding and repeated markers allowed.
-/
import FH.CY_QThrough
import FH.Marks_Incidence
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

open FH.RiskH.Prim
variable {Γ : FHG.Graph}
attribute [local irreducible] FHG.cps

omit [NeZero d] [NeZero J]
def carried (d J : ℕ) (p : FHG.Anchor.Copy × Cell) : Cell :=
  (atSite d p.1 p.2.1,p.2.2+p.1.2.2*J)

theorem copies_card : (FHG.cps 2).length = 125 := by
  unfold FHG.cps
  decide +kernel

theorem marked_copies (d J : ℕ) (M : FHG.Marks) :
    hit (FHG.liftM d J M) ⊆ ((FHG.cps 2).toFinset ×ˢ hit M).image (carried d J) := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  obtain ⟨c,hc,hp'⟩ := List.mem_flatMap.mp hp
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp'
  refine Finset.mem_image.mpr ⟨(c,atMark a),Finset.mem_product.mpr
    ⟨List.mem_toFinset.mpr hc,List.mem_toFinset.mpr (List.mem_map_of_mem ha)⟩,?_⟩
  simp only [atMark,carried,atSite]
  rw [← Int.cast_natCast (R:=ℝ) J,← Int.cast_mul,Int.floor_add_intCast]

theorem hit_lift (h : FHGR.U.NoIso Γ) (d J : ℕ) :
    (hit (FHG.liftM d J Γ.marks)).card ≤ 250*Γ.E := by
  refine (Finset.card_le_card (marked_copies d J Γ.marks)).trans
    (Finset.card_image_le.trans ?_)
  rw [Finset.card_product]
  have hn : (FHG.cps 2).toFinset.card ≤ 125 :=
    (List.toFinset_card_le _).trans copies_card.le
  exact (Nat.mul_le_mul hn (hit_le Γ h)).trans (by omega)

#print axioms hit_lift
end FH.CY.GT

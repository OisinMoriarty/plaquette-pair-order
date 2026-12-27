/-
The opposite tile on a core patch has exactly the same region and, in the temporal case, the same sites. Across all contacts the map to core tiles is injective.
-/
import FH.C8_Touch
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
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}

variable {T' : Tile}

theorem embed_opp (V : Box) (k : ℕ) (u : N3) (T : Tile) :
    (embed k (mate k u T.f) (flip T)).region V = (embed k u T).region V := by
  rcases T with ⟨f,j,b,d⟩
  cases f <;> simp [flip,Face.opp,embed,mate,QG.SH.B.a1,QG.SH.B.a2,axis,Tile.region]

theorem pair_inj (V : Box) (k : ℕ) (u : N3) : Function.Injective (pair V k u) := by
  intro T U h
  exact flip_inj (congrArg Prod.snd h)

theorem pair_injective (g : Mesh P c Q V k) (h : Touch k u T.f) (h' : Touch k y T'.f)
    (e : pair V k u T = pair V k y T') : u = y ∧ T = T' := by
  have hn : 5 ≤ 2^k := by have := g.toFit.num;omega
  have eq : T = T' := flip_inj (congrArg Prod.snd e)
  subst T'
  exact ⟨h.mate_inj h' (Mid.sub_inj g.toFit (h.mate_mid hn) (h'.mate_mid hn) (congrArg Prod.fst e)),rfl⟩

theorem pair_charged {E : Type} [AddCommMonoid E] [PartialOrder E] [IsOrderedAddMonoid E]
    {F : Finset Tile}
    {S : Finset (Box × Tile)} (hs : ∀ T ∈ F, pair V k u T ∈ S) {G : Box × Tile → E}
    (gp : ∀ p ∈ S, 0 ≤ G p) :
    ∑ T ∈ F, G (pair V k u T) ≤ ∑ p ∈ S, G p := by
  rw [← sum_image (pair_inj V k u).injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hs) (fun p hp _ => gp p hp)

namespace Touch
variable (ht : Touch k u T.f) (g : Mesh P c Q V k)
include ht g
theorem region (hT : T ∈ tilesAt T.j) :
    (pair V k u T).2.region (pair V k u T).1 = T.region (sub V k u) := by
  have hn : 5 ≤ 2^k := by have := g.toFit.num;omega
  exact (((ht.mate_mid hn).reg g (flip_mem hT)).symm.trans (embed_opp V k u T)).trans
    ((ht.mid hn).reg g hT)
theorem sites (hT : T ∈ tilesAt T.j) (hf : T.f.temporal = true) :
    (pair V k u T).2.sites (pair V k u T).1 = T.sites (sub V k u) := by
  have hn : 5 ≤ 2^k := by have := g.toFit.num;omega
  have ho : (flip T).f.temporal = true := by
    change T.f.opp.temporal = true
    generalize T.f = f at hf ⊢
    cases f <;> simp [Face.opp,Face.temporal] at hf ⊢
  change (flip T).sites (sub V k (mate k u T.f)) = T.sites (sub V k u)
  ext x
  rw [sites_iff ((ht.mate_mid hn).lat g) (flip_mem hT) ho,sites_iff ((ht.mid hn).lat g) hT hf]
  rw [show (flip T).region (sub V k (mate k u T.f)) = T.region (sub V k u) from ht.region g hT]
end Touch
end FH.C8
#print axioms FH.C8.pair_injective

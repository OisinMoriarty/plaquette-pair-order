/-
Free spatial links and the two opposite labels of a common crossing.
-/
import FH.C8_Words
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
namespace Wall
open Finset Classical
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile
  old layer Good amount mem_layer mem_old diff plane side Port xp yp tile_box tile_card
  oriented paint child paint_children child_bounds valAt val_root val_children actual_flux add_down)
variable {Q V W : Box} {k m n b : ℕ} {P : Params} {c : DConst} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u y : N3} {f : Face}
    {p : ZMod 2} {N : ℤ} {l r : Record} {x : Site} {t : ℝ} {T : Tile} {E : List Ev}
    {w : ℝ → Word}
open FH.QG.SH.B (plane_fh plane_fl fc_axis)

def links (k : ℕ) := ((univ : Finset (Fin 2)) ×ˢ skin (2^k)).filter fun e =>
  QF.nx (dE e.1) e.2 ∈ skin (2^k)
abbrev Link (k : ℕ) := ↥(links k)

namespace Link
variable (q : Link k)
def dir := q.val.1
def dim := dE (dir q)
def left := q.val.2
def right := QF.nx (dim q) (left q)
def pt (z : Fin 2) := if z = 0 then left q else right q
def face (z : Fin 2) := QG.Fc (dir q) z
theorem mem : (q.dim, q.left) ∈ seams (2^k) :=
  mem_seams.2 ⟨(mem_product.1 (mem_filter.1 q.property).1).2, (mem_filter.1 q.property).2⟩
theorem skn (z : Fin 2) : q.pt z ∈ skin (2^k) := by
  rcases f2 z with rfl | rfl; exacts [(mem_seams.1 q.mem).1, (mem_seams.1 q.mem).2]
theorem dim_ne : q.dim ≠ 2 := (dF_dE _).2
theorem neq : q.left ≠ q.right := fun h => by
  have e := congrFun h q.dim
  rw [right, nx_s] at e; omega
theorem pt_t (z : Fin 2) : q.pt z 2 = q.left 2 := by
  unfold pt right; split; rfl
  exact nx_n q.dim_ne.symm _
theorem fc0 : q.face 0 = fh q.dim := by
  unfold face dim
  rcases f2 q.dir with h | h <;> rw [h] <;> rfl
theorem fc1 : q.face 1 = fl q.dim := by
  unfold face dim
  rcases f2 q.dir with h | h <;> rw [h] <;> rfl
theorem lateral (z : Fin 2) : (q.face z).temporal = false := Fc_lat _ _
theorem free_side (z : Fin 2) : Loose k (q.pt z) (q.face z) := by
  rcases f2 z with rfl | rfl
  · rw [fc0, loose_fh]; exact q.mem
  · rw [fc1, loose_fl]; exact (free_nx _ _ _).2 q.mem
theorem plane_eq (z : Fin 2) : plane (q.pt z) (q.face z) = q.right := by
  rcases f2 z with rfl | rfl
  · rw [fc0, plane_fh]; rfl
  · rw [fc1, plane_fl]; rfl
theorem axis_eq (z : Fin 2) : axis (q.face z) = q.dim := fc_axis _ _
theorem axes (z : Fin 2) (g : Fin 3 → N3 → α) :
    g (axis (q.face z)) (plane (q.pt z) (q.face z)) = g q.dim q.right := by rw [axis_eq, plane_eq]

theorem loc {q q' : Link k} {z z' : Fin 2}
    (hu : q.pt z = q'.pt z') (hf : q.face z = q'.face z') : q = q' ∧ z = z' := by
  obtain ⟨hi, rfl⟩ := Fc_inj hf
  refine ⟨Subtype.ext (Prod.ext hi ?_), rfl⟩
  change q.left = q'.left
  rcases f2 z with rfl | rfl
  · exact hu
  · have hr : q.right = q'.right := hu
    rw [right, right, dim, dim, hi] at hr
    exact (QF.pv_nx _ _).symm.trans ((congrArg (QF.pv (dE q'.dir)) hr).trans (QF.pv_nx _ _))

theorem find (hf : Loose k u f) (ht : f.temporal = false) :
    ∃ (q : Link k) (z : Fin 2), u = q.pt z ∧ f = q.face z := by
  obtain ⟨i, z, rfl⟩ := face_Fc ht
  rcases f2 z with rfl | rfl
  · have e : QG.Fc i 0 = fh (dE i) := by rcases f2 i with rfl | rfl <;> rfl
    rw [e, loose_fh, mem_seams] at hf
    exact ⟨⟨(i,u), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, hf.1⟩, hf.2⟩⟩, 0, rfl, rfl⟩
  · have e : QG.Fc i 1 = fl (dE i) := by rcases f2 i with rfl | rfl <;> rfl
    rw [e, loose_fl, free_iff] at hf
    refine ⟨⟨(i,QF.pv (dE i) u), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, hf.2.1⟩, ?_⟩⟩,
      1, ?_, rfl⟩
    · change QF.nx (dE i) (QF.pv (dE i) u) ∈ skin (2^k)
      rw [nx_pv hf.1]
      exact hf.2.2
    · change u = QF.nx (dE i) (QF.pv (dE i) u)
      exact (nx_pv hf.1).symm

end Link


abbrev Tag (k n : ℕ) := Link k × Pair n
def unitsN (F : Fin 3 → N3 → ℤ) (x : Tag k n) :=
  rd (fun i j => (F x.1.dim x.1.right : ℝ) * i * j / ((2:ℝ)^n)^2) x.2.1 x.2.2
def unitsP (Fp : Fin 3 → N3 → ZMod 2) (x : Tag k n) :=
  paint (Fp x.1.dim x.1.right) (faceTile .x1hi x.2)
def signal (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) (x : Tag k n) :=
  portLetters (unitsN F x) (decide (unitsP Fp x = 1)) true
abbrev Entry (k n : ℕ) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) :=
  Σ x : Tag k n, Fin (signal F Fp x).length
theorem lat_target (W : Box) (x : Tag k n) (z : Fin 2) :
    target P W (F x.1.dim x.1.right) (faceTile (x.1.face z) x.2) = unitsN F x := by
  simp [unitsN, target, faceTile, dotTile, x.1.lateral]
  congr 1
  funext i j
  simp [pref, excess]
theorem count_links (k : ℕ) : Fintype.card (Link k) ≤ 2 * (2^k)^3 := by
  have hs : (skin (2^k)).card ≤ (2^k)^3 := by rw [card_skin]; omega
  rw [Fintype.card_coe, links]
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ hs


end Wall
end FH.C8
#print axioms FH.C8.Wall.Link.find
#print axioms FH.C8.Wall.lat_target


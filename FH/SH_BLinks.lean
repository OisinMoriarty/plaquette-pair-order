/-
  The free spatial faces and their ordinary moves. Each link records
  its negative-side shell cell and its positive spatial direction.
  The face labels on the two sides are opposite.
-/
import FH.SH_BInterfaces
noncomputable section
namespace FH.QG.SH.B
open FH FH.QF FH.Fin Finset Classical
variable {Q : Box} {m b k K : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u : N3}
    {f : Face} {d : Frame Q m b r}

def links (b : ℕ) := ((univ : Finset (Fin 2)) ×ˢ skin (b+2)).filter fun e =>
  QF.nx (dE e.1) e.2 ∈ skin (b+2)
abbrev Link (b : ℕ) := ↥(links b)

namespace Link
variable (q : Link b)
def dir := q.val.1
def dim := dE (dir q)
def left := q.val.2
def right := QF.nx (dim q) (left q)
def pt (z : Fin 2) := if z = 0 then left q else right q
def face (z : Fin 2) := QG.Fc (dir q) z
theorem mem : (q.dim, q.left) ∈ seams (b+2) :=
  mem_seams.2 ⟨(mem_product.1 (mem_filter.1 q.property).1).2, (mem_filter.1 q.property).2⟩
theorem skn (z : Fin 2) : q.pt z ∈ skin (b+2) := by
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
theorem free_side (z : Fin 2) : Free b (q.pt z) (q.face z) := by
  rcases f2 z with rfl | rfl
  · rw [fc0, free_fh]; exact q.mem
  · rw [fc1, free_fl]; exact (free_nx _ _ _).2 q.mem
theorem plane_eq (z : Fin 2) : plane (q.pt z) (q.face z) = q.right := by
  rcases f2 z with rfl | rfl
  · rw [fc0, plane_fh]; rfl
  · rw [fc1, plane_fl]; rfl
theorem axis_eq (z : Fin 2) : axis (q.face z) = q.dim := fc_axis _ _
theorem axes (z : Fin 2) (g : Fin 3 → N3 → α) :
    g (axis (q.face z)) (plane (q.pt z) (q.face z)) = g q.dim q.right := by rw [axis_eq, plane_eq]

theorem loc {q q' : Link b} {z z' : Fin 2}
    (hu : q.pt z = q'.pt z') (hf : q.face z = q'.face z') : q = q' ∧ z = z' := by
  obtain ⟨hi, rfl⟩ := Fc_inj hf
  refine ⟨Subtype.ext (Prod.ext hi ?_), rfl⟩
  change q.left = q'.left
  rcases f2 z with rfl | rfl
  · exact hu
  · have hr : q.right = q'.right := hu
    rw [right, right, dim, dim, hi] at hr
    exact (pv_nx _ _).symm.trans ((congrArg (QF.pv (dE q'.dir)) hr).trans (pv_nx _ _))

theorem find (hf : Free b u f) (ht : f.temporal = false) :
    ∃ (q : Link b) (z : Fin 2), u = q.pt z ∧ f = q.face z := by
  obtain ⟨i, z, rfl⟩ := face_Fc ht
  rcases f2 z with rfl | rfl
  · have e : QG.Fc i 0 = fh (dE i) := by rcases f2 i with rfl | rfl <;> rfl
    rw [e, free_fh, mem_seams] at hf
    exact ⟨⟨(i,u), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, hf.1⟩, hf.2⟩⟩, 0, rfl, rfl⟩
  · have e : QG.Fc i 1 = fl (dE i) := by rcases f2 i with rfl | rfl <;> rfl
    rw [e, free_fl, free_iff] at hf
    refine ⟨⟨(i,QF.pv (dE i) u), mem_filter.2 ⟨mem_product.2 ⟨mem_univ _, hf.2.1⟩, ?_⟩⟩,
      1, ?_, rfl⟩
    · change QF.nx (dE i) (QF.pv (dE i) u) ∈ skin (b+2)
      rw [nx_pv hf.1]
      exact hf.2.2
    · change u = QF.nx (dE i) (QF.pv (dE i) u)
      exact (nx_pv hf.1).symm

end Link


abbrev Tag (b : ℕ) (P : Params) (m : ℕ) := Link b × Pair P m
def unitsN (F : Fin 3 → N3 → ℤ) (x : Tag b P m) :=
  rd (fun i j => (F x.1.dim x.1.right : ℝ) * i * j / ((2:ℝ)^dep P m)^2) x.2.1 x.2.2
def unitsP (Fp : Fin 3 → N3 → ZMod 2) (x : Tag b P m) :=
  paint (Fp x.1.dim x.1.right) (faceTile .x1hi x.2)
def signal (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) (x : Tag b P m) :=
  portLetters (unitsN F x) (decide (unitsP Fp x = 1)) true
abbrev Entry (b : ℕ) (P : Params) (m : ℕ) (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) :=
  Σ x : Tag b P m, Fin (signal F Fp x).length
theorem lat_target (W : Box) (x : Tag b P m) (z : Fin 2) :
    target P W (F x.1.dim x.1.right) (faceTile (x.1.face z) x.2) = unitsN F x := by
  simp [unitsN, target, faceTile, dotTile, x.1.lateral]
  congr 1
  funext i j
  simp [pref, excess]
theorem count_links (b : ℕ) : Fintype.card (Link b) ≤ 2 * (b+2)^3 := by
  have hs : (skin (b+2)).card ≤ (b+2)^3 := by rw [card_skin]; omega
  rw [Fintype.card_coe, links]
  refine (card_filter_le _ _).trans ?_
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul_left _ hs

namespace Law
variable (h : Law d Pal P F A)
include h
theorem short (x : Tag b P m) : (signal F Fp x).length ≤ 5 := by
  have hl := h.lateral (x.1.free_side 0) (x.1.lateral 0) x.2.1 x.2.2
  rw [x.1.axes 0 F] at hl
  have hb : (unitsN F x).natAbs ≤ 3 := by
    rw [← lat_target (cell Q m d.hm r.y (x.1.pt 0)) x 0]; exact hl
  exact (port_len _ _ _).trans (Nat.add_le_add_right hb 2)
theorem slots (i : Entry b P m F Fp) : 2*i.2.val + i.1.1.dir.val < Pal.N := by
  have := h.short (Fp := Fp) i.1
  have := h.room
  omega
theorem count (en : 2 ^ k = b+2) (hk : k ≤ K) :
    (Fintype.card (Entry b P m F Fp) : ℝ) ≤ stdCap Pal K * (m : ℝ)^2 := by
  have ht : Fintype.card (Tag b P m) ≤ 2 * (2 ^ K)^3 * m^2 := by
    have hK : b+2 ≤ 2^K := en ▸ Nat.pow_le_pow_right (by decide : 0 < 2) hk
    simp only [Tag, Pair, Idx, Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul ((count_links b).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _))) ?_
    rw [pow_two]; exact Nat.mul_le_mul h.idx h.idx
  have ne : Fintype.card (Entry b P m F Fp) ≤ Fintype.card (Tag b P m) * Pal.N := by
    rw [Fintype.card_sigma]
    refine le_trans (sum_le_sum (g := fun _ => Pal.N) fun x _ => ?_) (by simp)
    rw [Fintype.card_fin]
    exact (h.short x).trans (show 5 ≤ Pal.N by have := h.room; omega)
  have := ne.trans (Nat.mul_le_mul_right _ ht)
  unfold stdCap
  rw [mul_right_comm _ (Pal.N : ℝ)]
  exact_mod_cast this
end Law
#print axioms Link.find
#print axioms Law.count
end FH.QG.SH.B

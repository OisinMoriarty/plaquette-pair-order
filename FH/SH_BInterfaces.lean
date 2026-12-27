/-
  The common word W₀(t) on the time seams of the block-shell division.
  At the outer ends use the prescribed words. Above and below the
  block use the repeated cell word. Free seams use the local palettes.
-/
import FH.SH_BWords
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin FH.HX.Cu Finset Classical
variable {Q : Box} {m b : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u v : N3}
    {f : Face} {d : Frame Q m b r} {lam : Record} {x : Site} {t : ℝ} {L : List Ev}

theorem column (hb : 0 < b) (h : free (b+2) 2 u) : 0 < u 2 ∧ u 2 < b+2 ∧
    (u 0 = 0 ∨ u 0 = b+1 ∨ u 1 = 0 ∨ u 1 = b+1) := by
  obtain ⟨h0, hp, hu⟩ := (free_iff _ _ _).1 h
  obtain ⟨h1, i, hi⟩ := mem_skin.1 hu
  obtain ⟨-, j, hj⟩ := mem_skin.1 hp
  refine ⟨h0, h1 _, ?_⟩
  fin_cases i <;> simp only [Fin.zero_eta, Fin.reduceFinMk] at hi
  · omega
  · omega
  fin_cases j <;> simp [QF.pv] at hj <;> omega

namespace Frame
variable (d : Frame Q m b r)
def Place (x : Site) (t : ℝ) (u : N3) :=
  x ∈ (cell Q m d.hm r.y u).sites ∧ t = (cell Q m d.hm r.y u).t0

theorem place_uniq (h1 : d.Place x t u) (h2 : d.Place x t v) : u = v := by
  obtain ⟨h1, e1⟩ := h1
  obtain ⟨h2, e2⟩ := h2
  rw [mem_s] at h1 h2
  funext i
  fin_cases i
  · exact step_uniq h1.1.1 h1.1.2 h2.1.1 h2.1.2
  · exact step_uniq h1.2.1 h1.2.2 h2.2.1 h2.2.2
  · have e := e1.symm.trans e2
    simp only [cell, add_right_inj] at e
    exact_mod_cast (mul_right_cancel₀ (show (m : ℝ) ≠ 0 by exact_mod_cast d.hm.ne') e)

theorem block_times : Q.t0 < (d.V none).t0 ∧ (d.V none).t1 < Q.t1 := by
  have m0 : (0 : ℝ) < m := by exact_mod_cast d.hm
  simp only [V, Bo, Option.elim, blk, blockBox, Box.t1, d.t]
  constructor <;> linarith

theorem surrounds (hx : x ∈ (cell Q m d.hm r.y u).sites)
    (h0 : 1 ≤ u 0 ∧ u 0 ≤ b) (h1 : 1 ≤ u 1 ∧ u 1 ≤ b) :
    x ∈ (d.V none).sites := by
  let y : N3 := ![u 0, u 1, 1]
  have hb := d.hb
  have h : y ∈ inner (b+2) := by
    apply mem_inner.2; intro i; fin_cases i <;> simp [y] <;> omega
  have ht := (cell Q m d.hm r.y y).hlen
  have hs : x ∈ (cell Q m d.hm r.y y).sites := hx
  exact (d.inside (t := (cell Q m d.hm r.y y).t0 + (cell Q m d.hm r.y y).len / 2)
    h hs (by rw [Box.t1]; constructor <;> linarith)).1

theorem beside (hx : x ∈ (cell Q m d.hm r.y u).sites) (hf : free (b+2) 2 u) :
    x ∉ (d.V none).sites := by
  intro h
  obtain ⟨-, -, h0⟩ := column d.hb hf
  rw [mem_s] at hx h
  simp only [V, Bo, Option.elim, cell, blk, blockBox, Nat.cast_mul] at hx h
  rcases h0 with e|e|e|e <;> rw [e] at hx <;> push_cast at hx <;> linarith

def words (Pal : Palette) (P : Params) (lam : Record)
    (F : Fin 3 → N3 → ℤ) (Fp : Fin 3 → N3 → ZMod 2) : ℝ → Word :=
  fun t x =>
    if t = Q.t0 then lam.wlo x else if t = Q.t1 then lam.whi x else
    if x ∈ (d.V none).sites then repeatWord Q m r x else
    if h : ∃ u, d.Place x t u then
      let u := Classical.choose h
      seamWord Pal P m (cell Q m d.hm r.y u) (F 2 u) (Fp 2 u) x
    else .e

local notation "w" => d.words Pal P lam F Fp
theorem words_first (x : Site) : w Q.t0 x = lam.wlo x := by simp [words]
theorem words_last (x : Site) : w Q.t1 x = lam.whi x := by
  have h : Q.t1 ≠ Q.t0 := by rw [Box.t1]; linarith [Q.hlen]
  simp [words, h]
theorem words_inner (hx : x ∈ (d.V none).sites) (ht : Q.t0 < t ∧ t < Q.t1) :
    w t x = repeatWord Q m r x := by
  rw [words, if_neg ht.1.ne', if_neg ht.2.ne, if_pos hx]
theorem words_low (hx : x ∈ (d.V none).sites) : w (d.V none).t0 x = repeatWord Q m r x :=
  d.words_inner hx ⟨d.block_times.1, lt_trans (by rw [Box.t1]; exact lt_add_of_pos_right _ (d.V none).hlen)
    d.block_times.2⟩
theorem words_high (hx : x ∈ (d.V none).sites) : w (d.V none).t1 x = repeatWord Q m r x :=
  d.words_inner hx ⟨lt_trans d.block_times.1 (by rw [Box.t1]; exact lt_add_of_pos_right _ (d.V none).hlen),
    d.block_times.2⟩

theorem words_copy (h : Front b u f) (ht : f.temporal = true)
    (hx : x ∈ (cell Q m d.hm r.y u).sites) :
    faceWord (cell Q m d.hm r.y u) w f x = repeatWord Q m r x := by
  have hm : (0 : ℝ) < m := by exact_mod_cast d.hm
  cases f <;> simp [Face.temporal] at ht
  · have h0 : u 2 = b+1 := h.1
    rw [faceWord, if_pos rfl]
    refine d.words_inner (d.surrounds hx (h.2 0 (by decide)) (h.2 1 (by decide))) ?_
    simp only [cell, Box.t1, d.t, h0]; push_cast; constructor <;> nlinarith
  · have h0 : u 2 = 0 := h.1
    rw [faceWord, if_neg (by decide)]
    refine d.words_inner (d.surrounds hx (h.2 0 (by decide)) (h.2 1 (by decide))) ?_
    simp only [cell, Box.t1, d.t, h0]; push_cast; constructor <;> nlinarith

theorem words_free (hf : free (b+2) 2 u) (h : d.Place x t u) :
    w t x = seamWord Pal P m (cell Q m d.hm r.y u) (F 2 u) (Fp 2 u) x := by
  obtain ⟨h1, h2, -⟩ := column d.hb hf
  have hm : (0 : ℝ) < m := by exact_mod_cast d.hm
  have h1' : (0 : ℝ) < u 2 := by exact_mod_cast h1
  have h2' : (u 2 : ℝ) < b+2 := by exact_mod_cast h2
  have ht : Q.t0 < t ∧ t < Q.t1 := by
    rw [h.2, Box.t1, d.t]
    simp only [cell]; constructor <;> nlinarith
  have ex : ∃ i, d.Place x t i := ⟨u, h⟩
  have e := d.place_uniq (Classical.choose_spec ex) h
  rw [words, if_neg ht.1.ne', if_neg ht.2.ne, if_neg (d.beside h.1 hf), dif_pos ex, e]

theorem words_tem (hf : Free b u f) (ht : f.temporal = true) (i j : Idx P m)
    (hx : x ∈ (dotTile f i j).sites (cell Q m d.hm r.y u)) :
    faceWord (cell Q m d.hm r.y u) w f x =
      tw Pal P (cell Q m d.hm r.y u) (F (axis f) (plane u f)) (Fp (axis f) (plane u f)) (dotTile f i j) x := by
  cases f <;> simp [Face.temporal] at ht
  · have h : free (b+2) 2 u := hf
    rw [faceWord, if_pos rfl, d.words_free h ⟨(mem_filter.1 hx).1, rfl⟩]
    exact seam_at (d.lattice u) (i,j) hx
  · have h : free (b+2) 2 (QF.nx 2 u) := hf
    have hp : d.Place x (cell Q m d.hm r.y u).t1 (QF.nx 2 u) := by
      refine ⟨(mem_filter.1 hx).1, ?_⟩
      simp [cell, Box.t1, QF.nx, add_mul, add_assoc]
    rw [faceWord, if_neg (by decide), d.words_free h hp]
    exact seam_at (d.lattice (QF.nx 2 u)) (i,j) hx
end Frame

theorem Law.temporal (H : Law d Pal P F A) (hf : Free b u f) (ht : f.temporal = true)
    (i j : Idx P m) :
    let V := cell Q m d.hm r.y u
    Leaf Pal P V (layer V lam (d.words Pal P lam F Fp) L)
      (F (axis f) (plane u f)) (Fp (axis f) (plane u f)) (dotTile f i j) :=
  H.leaf_tem ht hf i j _ fun _ hx => d.words_tem hf ht i j hx

#print axioms Frame.words_copy
#print axioms Law.temporal
end FH.QG.SH.B

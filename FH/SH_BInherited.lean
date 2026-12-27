/-
  Operation B. The actions on each inherited face are exactly the
  prescribed actions on the corresponding outer tile. In particular
  the half-open lower edge cannot lose an action at a time seam.
-/
import FH.SH_BTree
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin FH.HX.Sh FH.HX.Cu Finset Classical
variable {Q W : Box} {m b k : ℕ} {r : CellRec} {P : Params} {u : N3} {f : Face}
    {T : Tile} {a : Action} {Pal : Palette} {lam : Record} {w : ℝ → Word} {L : List Ev}

theorem temp_in {x : Site} (hf : f.temporal = true)
    (h : ((x.1 : ℝ), (x.2 : ℝ)) ∈ (⟨f,0,0,0⟩ : Tile).region W) : x ∈ W.sites := by
  rw [mem_s]
  cases f <;> simp [Face.temporal] at hf <;> simpa [Tile.region, ivl1, ivl2, xplane, -Int.cast_add] using h

namespace Frame
variable (d : Frame Q m b r) (hu : u ∈ skin (b+2))
local notation "V" => (cell Q m d.hm r.y u)

theorem at_low (h : Rim b u .tlo) : (V).t0 = Q.t0 := by
  change u 2 = 0 at h
  simp [cell, h]
theorem at_high (h : Rim b u .thi) : (V).t1 = Q.t1 := by
  change u 2 = b + 1 at h
  simp only [cell, Box.t1, d.t, h]
  push_cast; ring

include hu
theorem avoids (ho : Ro Q lam (Sm3 (coarse Q (b+2) m))) (ha : a ∈ lam.acts) :
    a.t ≠ (V).t0 := by
  by_cases h : u 2 = 0
  · rw [d.at_low h]; exact (ho.wf a ha).2.1.ne'
  intro e
  exact ho.tm a ha ⟨u 2, ⟨Nat.pos_of_ne_zero h, (mem_skin.1 hu).1 _⟩, by simp [coarse, cell] at e ⊢; exact e.symm⟩

theorem inherited_in (ho : Ro Q lam (Sm3 (coarse Q (b+2) m))) (ha : a ∈ lam.acts)
    (hr : Rim b u a.f) (hy : a.foot ∈ (⟨a.f,0,0,0⟩ : Tile).region V) : inB V a := by
  have e := d.avoids hu ho ha
  obtain ⟨-, -, hf, -, he, hc⟩ := good_half ho.wf ha (ho.half a ha)
  rw [he] at hy
  have hi (h : a.t ∈ ivlt V 0 0) : (V).t0 < a.t ∧ a.t < (V).t1 := by
    simp [ivlt, tplane] at h
    exact ⟨lt_of_le_of_ne h.1 e.symm, h.2⟩
  have h1 (x : ℤ) (h : (x : ℝ) ∈ ivl1 V 0 0) : (V).x1 ≤ x ∧ x < (V).x1 + (V).L1 := by
    simpa [ivl1, xplane, -Int.cast_add] using h
  have h2 (x : ℤ) (h : (x : ℝ) ∈ ivl2 V 0 0) : (V).x2 ≤ x ∧ x < (V).x2 + (V).L2 := by
    simpa [ivl2, xplane, -Int.cast_add] using h
  have hm := d.hm
  change a.u.x ∈ (V).sites ∧ (V).t0 < a.t ∧ a.t < (V).t1
  rw [mem_s]
  generalize a.f = f at hr hf hc hy
  cases f <;> simp only [Face.temporal, Bool.true_eq_false] at hf
  · change u 0 = 0 at hr
    refine ⟨⟨?_, h2 _ hy.1⟩, hi hy.2⟩
    simp [cell, hr, show a.u.x.1 = Q.x1 from hc, hm]
  · change u 0 = b + 1 at hr
    refine ⟨⟨?_, h2 _ hy.1⟩, hi hy.2⟩
    simp only [cell, hr, show a.u.x.1 = Q.x1 + Q.L1 - 1 from hc, d.x]
    push_cast; constructor <;> linarith
  · change u 1 = 0 at hr
    refine ⟨⟨h1 _ hy.1, ?_⟩, hi hy.2⟩
    simp [cell, hr, show a.u.x.2 = Q.x2 from hc, hm]
  · change u 1 = b + 1 at hr
    refine ⟨⟨h1 _ hy.1, ?_⟩, hi hy.2⟩
    simp only [cell, hr, show a.u.x.2 = Q.x2 + Q.L2 - 1 from hc, d.y]
    push_cast; constructor <;> linarith

theorem old_tile (ho : Ro Q lam (Sm3 (coarse Q (b+2) m)))
    (hr : Rim b u T.f) (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j)
    (no : ∀ a ∈ hv V L, a.f ≠ T.f) :
    onTile V (layer V lam w L) T = onTile V lam T := by
  let p := fun a : Action => decide (a.f = T.f ∧ a.foot ∈ T.region V)
  have fresh : (hv V L).filter p = [] :=
    List.filter_eq_nil_iff.2 fun a ha => by simp [p, no a ha]
  change (old V lam ++ hv V L).filter p = lam.acts.filter p
  rw [List.filter_append, fresh, List.append_nil, old, List.filter_filter]
  refine List.filter_congr fun a ha => ?_
  rw [Bool.eq_iff_iff]
  simp only [p, Bool.and_eq_true, decide_eq_true_eq, and_iff_left_iff_imp]
  rintro ⟨he, h⟩
  have hh := tile_sub (d.lattice u) T.f T.j T.k1 T.k2 h1 h2 h
  rw [← he] at hr hh
  exact d.inherited_in hu ho ha hr hh

variable (o : Outer P Q k m) (en : 2^k = b + 2)
include o en

omit o in
theorem in_range : ∀ i, u i < 2 ^ k := by rw [en]; exact (mem_skin.1 hu).1

theorem rim_tile (ho : Ro Q lam (Sm3 (coarse Q (b+2) m)))
    (hr : Rim b u T.f) (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j)
    (no : ∀ a ∈ hv V L, a.f ≠ T.f) :
    onTile V (layer V lam w L) T = onTile Q lam (embed k u T) := by
  rw [d.old_tile hu ho hr h1 h2 no, onTile, onTile, d.region_eq o (in_range hu en) h1 h2]
  rfl

theorem rim_sites (hf : T.f.temporal = true)
    (h1 : T.k1 < 2^T.j) (h2 : T.k2 < 2^T.j) :
    (embed k u T).sites Q = T.sites V := by
  ext x
  rw [Tile.sites, Tile.sites, mem_filter, mem_filter, d.region_eq o (in_range hu en) h1 h2]
  exact ⟨fun h => ⟨temp_in hf (tile_sub (d.lattice u) T.f T.j T.k1 T.k2 h1 h2 h.2), h.2⟩,
    fun h => ⟨(d.bound hu).1 h.1, h.2⟩⟩

omit o en in
theorem rim_word (hr : Rim b u f) (hf : f.temporal = true)
    (h0 : ∀ x ∈ Q.sites, w Q.t0 x = lam.wlo x) (h1 : ∀ x ∈ Q.sites, w Q.t1 x = lam.whi x) :
    ∀ x ∈ (V).sites, faceWord V w f x = (if f = .tlo then lam.wlo else lam.whi) x := by
  intro x hx
  cases f <;> simp [Face.temporal] at hf
  · rw [faceWord, if_pos rfl, if_pos rfl, d.at_low hr]
    exact h0 _ ((d.bound hu).1 hx)
  · rw [faceWord, if_neg (by decide), if_neg (by decide), d.at_high hr]
    exact h1 _ ((d.bound hu).1 hx)

end Frame
#print axioms Frame.rim_tile
#print axioms Frame.rim_sites
#print axioms Frame.rim_word
end FH.QG.SH.B

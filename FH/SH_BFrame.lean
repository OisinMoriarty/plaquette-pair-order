/-
  Coordinates of the actual division. The index b is the block side
  in cells, so the surrounding box has b+2 cells in every direction.
-/
import FH.SH_BRim
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset
variable {Q : Box} {m b : ℕ} {u : N3} {r : CellRec} {k : ℕ} {P : Params}
  {Pal : Palette} {lam : Record} {a : Action} {c : DConst} {qP : ℕ}

abbrev Pieces (b : ℕ) := Option (Index (b + 2))
def sk (hu : u ∈ skin (b + 2)) : Index (b + 2) := (skin (b + 2)).equivFin ⟨u, hu⟩
@[simp] theorem ix_sk (hu : u ∈ skin (b + 2)) : ix (b + 2) (sk hu) = u := by simp [ix, sk]
theorem ix_eq (hu : u ∈ skin (b + 2)) (i : Index (b + 2)) : i = sk hu ↔ ix (b + 2) i = u :=
  ⟨fun e => by rw [e, ix_sk], fun h => ix_inj _ (h.trans (ix_sk hu).symm)⟩

def shiftZ (Q : Box) (m : ℕ) (r : CellRec) : Site := (Q.x1 + m - r.y.1.1, Q.x2 + m - r.y.1.2)
def shiftT (Q : Box) (m : ℕ) (r : CellRec) : ℤ := ⌊Q.t0 + m - r.y.2⌋

structure Frame (Q : Box) (m b : ℕ) (r : CellRec) : Prop where
  hm : 0 < m
  hb : 0 < b
  x : Q.L1 = (b + 2) * m
  y : Q.L2 = (b + 2) * m
  t : Q.len = ((b : ℝ) + 2) * m
  m16 : (16 : ℝ) ≤ m
  dv : b₀ ∣ m
  x0 : (b₀ : ℤ) ∣ Q.x1 - r.y.1.1
  y0 : (b₀ : ℤ) ∣ Q.x2 - r.y.1.2
  tm : (shiftT Q m r : ℝ) = Q.t0 + m - r.y.2
  geo : Geo m hm r

theorem frame_of (h : Outer P Q k m) (he : 2 ^ k = b + 2) (hb : 0 < b)
    (hq : CPis c qP) (h1 : ((b₀ * qP : ℕ) : ℤ) ∣ Q.x1 - r.y.1.1)
    (h2 : ((b₀ * qP : ℕ) : ℤ) ∣ Q.x2 - r.y.1.2) (ht : ∃ i : ℤ, Q.t0 = r.y.2 + i * c.cP)
    {hm : 0 < m} (g : Geo m hm r) : Frame Q m b r := by
  have hd : (b₀ : ℤ) ∣ (↑(b₀ * qP : ℕ) : ℤ) := by push_cast; exact dvd_mul_right _ _
  refine ⟨hm, hb, h.x.trans (by rw [he]), h.y.trans (by rw [he]), ?_, h.m16, h.dv,
    hd.trans h1, hd.trans h2, ?_, g⟩
  · have e : (2 : ℝ)^k = b + 2 := by exact_mod_cast he
    rw [h.t, e]
  · obtain ⟨i, hi⟩ := ht
    have e : Q.t0 + m - r.y.2 = ((i * (b₀ * qP) + m : ℤ) : ℝ) := by rw [hi, hq.2]; push_cast; ring
    rw [shiftT, e, Int.floor_intCast]

namespace Frame
variable (d : Frame Q m b r)
def V : Pieces b → Box := Bo (blk Q m b d.hm d.hb r.y) (cells Q (b + 2) m d.hm r.y)
theorem some_sk (hu : u ∈ skin (b + 2)) : d.V (some (sk hu)) = cell Q m d.hm r.y u := by
  simp [V, Bo, cells]
theorem some_ix (i : Index (b + 2)) : d.V (some i) = cell Q m d.hm r.y (ix (b + 2) i) := rfl
theorem part : Lay univ d.V Q (Sm3 (coarse Q (b + 2) m)) (fun i => start (b + 2) i 2) := by
  have hb := d.hb
  exact layout (by omega) d.hm d.m16 d.x d.y (by push_cast; exact d.t) r.y
theorem D : Dv univ d.V Q (Sm3 (coarse Q (b + 2) m)) := d.part.D

theorem bound (hu : u ∈ skin (b + 2)) :
    (cell Q m d.hm r.y u).sites ⊆ Q.sites ∧ Q.t0 ≤ (cell Q m d.hm r.y u).t0 ∧
      (cell Q m d.hm r.y u).t1 ≤ Q.t1 := by
  have h := d.D.sub (some (sk hu)) (mem_univ _)
  rwa [d.some_sk] at h

theorem shift (u : N3) :
    Shift (cutBox m d.hm r.y) (cell Q m d.hm r.y u) (offset Q m r.y u) :=
  shift_cell d.hm u d.x0 d.y0 d.dv

theorem shell_old (hl : StdPorts Pal P Q lam) (hu : u ∈ skin (b + 2))
    (ha : a ∈ old (cell Q m d.hm r.y u) lam) : Good (cell Q m d.hm r.y u) a ∧ Rim b u a.f :=
  good_old hu d.x d.y hl ha

theorem block_old (hl : StdPorts Pal P Q lam) : old (d.V none) lam = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  intro a ha
  obtain ⟨ha, hi⟩ := mem_old.1 ha
  have h := (good_half hl.wf ha (hl.half a ha)).2.2.2.2.2
  have hs := mem_s.1 hi.1
  have hm := d.hm
  simp only [V, Bo, Option.elim, blk, blockBox, Nat.cast_mul] at hs
  rw [d.x, d.y] at h
  push_cast at h
  generalize a.f = f at h
  cases f <;> simp only at h <;> linarith

theorem inside (hu : u ∈ inner (b + 2)) {x : Site} (hx : x ∈ (cell Q m d.hm r.y u).sites)
    {t : ℝ} (ht : (cell Q m d.hm r.y u).t0 < t ∧ t < (cell Q m d.hm r.y u).t1) :
    x ∈ (d.V none).sites ∧ (d.V none).t0 < t ∧ t < (d.V none).t1 := by
  have h (i) : 1 ≤ u i ∧ u i ≤ b := by have := mem_inner.1 hu i; omega
  have hz (i) : (m : ℤ) ≤ u i * (m : ℤ) ∧ u i * (m : ℤ) ≤ b * (m : ℤ) := by
    exact ⟨le_mul_of_one_le_left (by positivity) (by exact_mod_cast (h i).1),
      mul_le_mul_of_nonneg_right (by exact_mod_cast (h i).2) (by positivity)⟩
  have ht' : (m : ℝ) ≤ (u 2 : ℝ) * m ∧ (u 2 : ℝ) * m ≤ (b : ℝ) * m := by
    exact ⟨le_mul_of_one_le_left (by positivity) (by exact_mod_cast (h 2).1),
      mul_le_mul_of_nonneg_right (by exact_mod_cast (h 2).2) (by positivity)⟩
  rw [mem_s] at hx ⊢
  simp only [V, Bo, Option.elim, cell, blk, blockBox, Box.t1, Nat.cast_mul] at hx ht ⊢
  have := hz 0
  have := hz 1
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> linarith

end Frame
#print axioms frame_of
#print axioms Frame.block_old
#print axioms Frame.inside
end FH.QG.SH.B

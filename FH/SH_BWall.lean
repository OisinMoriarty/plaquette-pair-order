/-
  On a shell cell's raw face, the new half-actions reproduce exactly
  one copied face at independent local times. On a temporal interface
  the repeated word reproduces that face, and there are no actions.
-/
import FH.SH_BSame
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset Classical
variable {Q : Box} {m b : ℕ} {r : CellRec} {S : Rid b r → ℝ} {a : Action}
    {Pal : Palette} {P : Params} {lam : Record} {L : List Ev} {w : ℝ → Word}
    {U : Type} {E : U → CutEv} {s : All U b r → ℝ} {u : N3} {f : Face}

def wallData (Q : Box) (m : ℕ) (hb : 0 < b) (S : Rid b r → ℝ) (u : N3) :=
  r.data (wallT Q m hb S u true) (wallT Q m hb S u false)

theorem wall_times (hs : FitsRaw Q m S) (hb : 0 < b) (u : N3) (h : Bool) :
    wallT Q m hb S u h ∈ r.times := times hs hb _ _ _ _

theorem data_side (hb : 0 < b) :
    a ∈ side (wallData Q m hb S u) f ↔
      ∃ (k : Fin r.n) (h : Bool), facet (r.ev k) h = f ∧
        a = half (r.ev k) h (wallT Q m hb S u h k) := by
  rw [wallData, side_of_data]
  refine exists_congr fun k => exists_congr fun h => ?_
  cases h <;> rfl

theorem raw_image (hb : 0 < b) (hm : 0 < m) (hf : Front b u f) :
    a ∈ (side (wallData Q m hb S u) f).map (moveBy (offset Q m r.y u)
         ((cell Q m hm r.y u).t0 - (cutBox m hm r.y).t0)) ↔
      ∃ j, u = shell j ∧ a = shellAct Q m S j := by
  have eq (j : Rid b r) : (cell Q m hm r.y (shell j)).t0 - (cutBox m hm r.y).t0 = delta Q m j := by
    simp only [cell, cutBox, shell, t_rod, delta]
  rw [List.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨k, h, rfl, rfl⟩ := (data_side hb).1 hz
    obtain ⟨j, rfl, hs, rfl⟩ := shell_back hf
    refine ⟨j, rfl, ?_⟩
    have hh : h = !sign j := by simp [hs]
    rw [translated_shell, eq, hh, wall_at]; rfl
  · rintro ⟨j, rfl, rfl⟩
    have ef := hf.unique (shell_front j)
    rw [eq, translated_shell]
    refine ⟨_, (data_side hb).2 ⟨j.2, !sign j, ef, ?_⟩, rfl⟩
    rw [wall_at]; rfl

theorem raw_image_nd (hs : FitsRaw Q m S) (hb : 0 < b) {hm : 0 < m} (g : Geo m hm r)
    (u : N3) (f : Face) (z : Site) (δ : ℝ) :
    ((side (wallData Q m hb S u) f).map (moveBy z δ)).Nodup := by
  have hn := clock_unique g (wall_times hs hb u true) (wall_times hs hb u false) f
  refine List.pairwise_map.2 ((List.pairwise_map.1 hn).imp fun {x y} h eq => ?_)
  exact h (add_right_cancel (congrArg Action.t eq))

theorem repeat_at (hm : 0 < m) (Q : Box) (u : N3)
    {x : Site} (hx : x ∈ (cutBox m hm r.y).sites) :
    repeatWord Q m r (R3.eAdd (offset Q m r.y u) x) = r.w x := by
  have h (a l : ℤ) (k : ℕ) (h1 : l ≤ a) (h2 : a < l + (m : ℤ)) (q : ℤ) :
      liftZ m l (a + (q + k * m - l) - (q + m - l)) = a := by
    rw [liftZ, show a + (q + k * m - l) - (q + m - l) - l =
      (a - l) + ((k : ℤ) - 1) * m by ring, Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  rw [mem_s] at hx
  simp only [cutBox] at hx
  simp only [repeatWord, shiftZ, R3.eAdd, offset, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
    h _ _ _ hx.1.1 hx.1.2, h _ _ _ hx.2.1 hx.2.2]

def faceWord (W : Box) (w : ℝ → Word) (f : Face) := if f = .tlo then w W.t0 else w W.t1

namespace Frame
variable (d : Frame Q m b r)
theorem raw_in_cell (hs : FitsRaw Q m S) (hu : u ∈ skin (b + 2)) (j : Rid b r) :
    a ∈ hv1 (cell Q m d.hm r.y u) (S j, event (rawE Q m j)) ↔
      u = shell j ∧ a = shellAct Q m S j := by
  have e := d.raw_shell (a := a) j hs (sk hu)
  rwa [d.some_sk, ix_sk] at e

theorem wall (hl : StdPorts Pal P Q lam)
    (hp : Play (Sum.elim E (rawE Q m)) s L)
    (hs : FitsRaw Q m (fun j => s (.inr j)))
    (hu : u ∈ skin (b + 2)) (hf : Front b u f)
    (hfree : ∀ i, ∀ a ∈ hv1 (cell Q m d.hm r.y u) (s (.inl i), event (E i)), Free b u a.f)
    (ht : f.temporal = true → ∀ x ∈ (cell Q m d.hm r.y u).sites,
       faceWord (cell Q m d.hm r.y u) w f x = repeatWord Q m r x) :
    Wall (cutBox m d.hm r.y) (wallData Q m d.hb (fun j => s (.inr j)) u)
      (cell Q m d.hm r.y u) (layer (cell Q m d.hm r.y u) lam w L) f (offset Q m r.y u) := by
  have ho (a : Action) (ha : a ∈ old (cell Q m d.hm r.y u) lam) : a.f ≠ f :=
    fun h => hf.no_rim (h ▸ (d.shell_old hl hu ha).2)
  refine ⟨d.shift u, ?_, ?_, ?_⟩
  · refine (List.perm_ext_iff_of_nodup (hp.side_nd f w ho) (raw_image_nd hs d.hb d.geo _ _ _ _)).2
      fun a => ?_
    rw [mem_side, mem_layer, hp.fresh, raw_image d.hb d.hm hf]
    constructor
    · rintro ⟨ha | ⟨i, hi⟩, he⟩
      · exact (ho a ha he).elim
      cases i with
      | inl i => exact (hf.not_free d.hb (he ▸ hfree i a hi)).elim
      | inr j => exact ⟨j, (d.raw_in_cell hs hu j).1 hi⟩
    · rintro ⟨j, e, rfl⟩
      exact ⟨Or.inr ⟨.inr j, (d.raw_in_cell hs hu j).2 ⟨e, rfl⟩⟩,
        (shell_f j).trans (hf.unique (by rw [e]; exact shell_front j))⟩
  · rintro rfl x hx
    exact (ht rfl _ (((d.shift u).mem _).2 hx)).trans (repeat_at d.hm Q u hx)
  · rintro rfl x hx
    exact (ht rfl _ (((d.shift u).mem _).2 hx)).trans (repeat_at d.hm Q u hx)
end Frame
#print axioms Frame.wall
end FH.QG.SH.B

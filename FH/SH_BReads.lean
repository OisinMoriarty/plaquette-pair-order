/-
  Reading the ordinary spatial ports after sorting all new times.
  Exactly one link contributes to each free lateral face. The foot
  determines the elementary tile and the slot the exchange.
-/
import FH.SH_BStdClock
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF FH.Fin Finset Classical
variable {Q W : Box} {m b : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u : N3}
    {d : Frame Q m b r} {i j : Entry b P m F Fp} {a : Action}
    {s : All (Entry b P m F Fp) b r → ℝ} {lam : Record} {L : List Ev}
    {w : ℝ → Word} {x : Tag b P m} {z : Fin 2}

def act (W : Box) (s : All (Entry b P m F Fp) b r → ℝ) (z : Fin 2) (i : Entry b P m F Fp) :=
  sideAct W i z (s (.inl i))

structure Reads (d : Frame Q m b r) (Pal : Palette) (A : ℝ) (lam : Record)
    (s : All (Entry b P m F Fp) b r → ℝ) (L : List Ev) : Prop where
  law : Law d Pal P F A
  old : StdPorts Pal P Q lam
  std : ∀ i, InSlot Pal (stdLo d Pal i) (s (.inl i))
  raw : FitsRaw Q m (fun j => s (.inr j))
  play : Play (Sum.elim (stdE d Pal) (rawE Q m)) s L
  inj : Function.Injective s

namespace Reads
variable (h : Reads d Pal A lam s L)
local notation "V" => (cell Q m d.hm r.y u)
include h

theorem no_old (hu : u = x.1.pt z) (ha : a ∈ B.old V lam) : a.f ≠ x.1.face z := by
  subst u
  intro e
  exact (d.shell_old h.old (x.1.skn z) ha).2.not_free (e.symm ▸ x.1.free_side z)

theorem by_face (hu : u = x.1.pt z) :
    a ∈ side (layer V lam w L) (x.1.face z) ↔
      ∃ i : Entry b P m F Fp, i.1.1 = x.1 ∧ a = act V s z i := by
  rw [mem_side, mem_layer, h.play.fresh]
  constructor
  · rintro ⟨ha | ⟨i | j, ha⟩, ef⟩
    · exact (h.no_old hu ha ef).elim
    · obtain ⟨z', e, rfl⟩ := (h.law.hit (hu.symm ▸ x.1.skn z) (h.std i)).1 ha
      obtain ⟨el, rfl⟩ := Link.loc (e.symm.trans hu) ef
      exact ⟨i, el, rfl⟩
    · have hf := d.front_hit (hu.symm ▸ x.1.skn z) h.raw j ha
      rw [hu, ef] at hf
      exact (hf.not_free d.hb (x.1.free_side z)).elim
  · rintro ⟨i, hi, rfl⟩
    refine ⟨Or.inr ⟨.inl i, (h.law.hit (hu.symm ▸ x.1.skn z) (h.std i)).2 ⟨z, ?_, rfl⟩⟩, ?_⟩
    · rw [hi]; exact hu
    · change i.1.1.face z = x.1.face z
      rw [hi]

theorem tile (hu : u = x.1.pt z) :
    a ∈ onTile V (layer V lam w L) (faceTile (x.1.face z) x.2) ↔
      ∃ k : Fin (signal F Fp x).length, act V s z ⟨x,k⟩ = a := by
  rw [tile_side, List.mem_filter, decide_eq_true_eq]
  change (a ∈ side _ (x.1.face z) ∧ _) ↔ _
  rw [h.by_face hu]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, ht⟩
    have eu : u = i.1.1.pt z := by rw [hi]; exact hu
    have el : i.1.1.face z = x.1.face z := by rw [hi]
    rw [← el] at ht
    have hy := h.law.point_region i.1.1.dir z i.1.2 (h.law.slot (h.std i) eu).iv
    have ep : i.1 = x := Prod.ext hi (dot_uniq (d.lattice u) hy ht)
    rcases i with ⟨y,k⟩
    change y = x at ep
    subst y
    exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    exact ⟨⟨⟨x,k⟩, rfl, rfl⟩, h.law.point_region x.1.dir z x.2 (h.law.slot (h.std ⟨x,k⟩) hu).iv⟩

theorem perm (hu : u = x.1.pt z) (w : ℝ → Word) :
    (onTile V (layer V lam w L) (faceTile (x.1.face z) x.2)).Perm
      (List.ofFn fun k : Fin (signal F Fp x).length => act V s z ⟨x,k⟩) := by
  refine (List.perm_ext_iff_of_nodup ?_ ?_).2 (fun a => by rw [List.mem_ofFn]; exact h.tile hu)
  · rw [tile_side]
    exact (h.play.side_nd _ w fun _ ha => h.no_old hu ha).filter _
  · refine List.nodup_ofFn.2 (fun k l he => ?_)
    have e := Sum.inl.inj (h.inj (congrArg Action.t he))
    exact eq_of_heq (Sigma.mk.inj_iff.1 e).2

theorem letters (hu : u = x.1.pt z) (w : ℝ → Word) :
    ((onTile V (layer V lam w L) (faceTile (x.1.face z) x.2)).map fun a => (a.u.a, a.u.a')).Perm
      ((signal F Fp x).map (chooseSide z)) := by
  have e := (h.perm hu w).map fun a => (a.u.a, a.u.a')
  rw [List.map_ofFn] at e
  conv_rhs => rw [← List.ofFn_get (signal F Fp x), List.map_ofFn]
  exact e

theorem schedule (hu : u = x.1.pt z)
    (ha : a ∈ onTile V (layer V lam w L) (faceTile (x.1.face z) x.2)) :
    ∃ k < Pal.N, tplane V (dep P m) x.2.2 + Pal.lo k ≤ a.t ∧
      a.t ≤ tplane V (dep P m) x.2.2 + Pal.lo k + Pal.len := by
  obtain ⟨k, rfl⟩ := (h.tile hu).1 ha
  have hs := h.law.slot (h.std ⟨x,k⟩) hu
  exact ⟨_, hs.num, hs.ok⟩

end Reads
#print axioms Reads.letters
#print axioms Reads.schedule
end FH.QG.SH.B

/-
  The ordinary crossings, on both sides of every spatial seam.
-/
import FH.SH_BTime
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF FH.Fin Finset Classical
variable {Q W : Box} {m b : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A t : ℝ} {u : N3}
    {d : Frame Q m b r} {i j : Entry b P m F Fp} {a : Action}

def ltr (i : Entry b P m F Fp) := (signal F Fp i.1).get i.2
def chooseSide (z : Fin 2) (p : Letter × Letter) := if z = 0 then p else p.swap
def stdE (d : Frame Q m b r) (Pal : Palette) (i : Entry b P m F Fp) : CutEv where
  hor := decide (i.1.1.dir = 0)
  xhi := point (cell Q m d.hm r.y (i.1.1.pt 0)) i.1.1.dir 0 i.1.2.1
  xlo := point (cell Q m d.hm r.y (i.1.1.pt 1)) i.1.1.dir 1 i.1.2.1
  a := (ltr i).1
  a' := (ltr i).2
  b := (ltr i).2
  b' := (ltr i).1
  lo := stdLo d Pal i
  len := Pal.len
def sideAct (W : Box) (i : Entry b P m F Fp) (z : Fin 2) (t : ℝ) : Action :=
  let x := point W i.1.1.dir z i.1.2.1
  let f := i.1.1.face z
  let p := chooseSide z (ltr i)
  ⟨t, ⟨x, p.1, p.2⟩, f, faceFoot f x t, .half⟩

theorem legal_swap {N : ℤ} {π s : Bool} {l : Letter × Letter} (hl : l ∈ portLetters N π s) :
    ordMove l.1 l.2 l.2 l.1 = true := by
  unfold portLetters at hl
  rcases List.mem_append.1 hl with h | h
  · have := (List.mem_replicate.1 h).2; split_ifs at this <;> rw [this] <;> decide
  · cases π <;> cases s <;> simp at h <;> rcases h with rfl | rfl <;> decide

theorem side_0 (d : Frame Q m b r) (Pal : Palette) (i : Entry b P m F Fp) (t : ℝ) :
    (stdE d Pal i).actHi t = sideAct (cell Q m d.hm r.y (i.1.1.pt 0)) i 0 t := by
  simp [CutEv.actHi, CutEv.fhi, stdE, sideAct, chooseSide, Link.face, QG.Fc]
theorem side_1 (d : Frame Q m b r) (Pal : Palette) (i : Entry b P m F Fp) (t : ℝ) :
    (stdE d Pal i).actLo t = sideAct (cell Q m d.hm r.y (i.1.1.pt 1)) i 1 t := by
  simp [CutEv.actLo, CutEv.flo, stdE, sideAct, chooseSide, Link.face, QG.Fc]

namespace Law
variable (h : Law d Pal P F A)
local notation "V" => (cell Q m d.hm r.y u)
include h

theorem through (hi : InSlot Pal (stdLo d Pal i) t) :
    Through d.V (some (sk (i.1.1.skn 0))) (some (sk (i.1.1.skn 1))) (stdE d Pal i) t := by
  refine ⟨?_, d.nbr_point _ _, legal_swap (List.get_mem _ i.2), ?_, ?_, ?_, ?_⟩
  · intro he
    have e := congrArg (ix (b+2)) (Option.some.inj he)
    rw [ix_sk, ix_sk] at e
    exact i.1.1.neq e
  · rw [d.some_sk]; exact h.point_mem _ _ _
  · rw [d.some_sk]; exact h.point_mem _ _ _
  · rw [d.some_sk]; exact (h.slot hi (z := 0) rfl).within
  · rw [d.some_sk]; exact (h.slot hi (z := 1) rfl).within

theorem std_ok (i : Entry b P m F Fp) : (event (stdE d Pal i)).ok Q.sites := by
  have hv : InSlot Pal (stdLo d Pal i) (stdLo d Pal i) := ⟨le_rfl, le_add_of_nonneg_right Pal.hlen.le⟩
  exact ((h.through hv).ok d.D).1

theorem cross (hi : InSlot Pal (stdLo d Pal i) t) :
    Q.t0 < t ∧ t < Q.t1 ∧ t ∉ Sm3 (coarse Q (b+2) m) ∧ Cr univ d.V t (event (stdE d Pal i)) := by
  have e := h.through hi
  obtain ⟨a, b⟩ := e.inside d.D
  exact ⟨a, b, off_mesh (h.slot hi (z := 0) rfl).within, e.cr d.D⟩

theorem miss (hi : InSlot Pal (stdLo d Pal i) t) : hv1 (d.V none) (t, event (stdE d Pal i)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.2
  intro a
  rw [(h.through hi).hv_mem d.D]
  simp

theorem hit (hu : u ∈ skin (b+2)) (hi : InSlot Pal (stdLo d Pal i) t) :
    a ∈ hv1 V (t, event (stdE d Pal i)) ↔ ∃ z, u = i.1.1.pt z ∧ a = sideAct V i z t := by
  rw [← d.some_sk hu, (h.through hi).hv_mem d.D, d.some_sk, Option.some.injEq, Option.some.injEq,
    ix_eq (i.1.1.skn 0), ix_eq (i.1.1.skn 1), ix_sk, side_0, side_1]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
  · rintro ⟨z, rfl, rfl⟩
    rcases f2 z with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

end Law
#print axioms Law.through
#print axioms Law.hit
end FH.QG.SH.B

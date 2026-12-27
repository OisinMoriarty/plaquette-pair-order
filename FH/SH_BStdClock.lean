/-
  Site separation for ordinary crossings. A collision would force
  the interval, slot, link and elementary tile to agree and hence
  identify the two exchanges.
-/
import FH.SH_BBond
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF FH.Fin Finset Classical
variable {Q W : Box} {m b : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A t t' : ℝ} {u : N3}
    {d : Frame Q m b r} {i j : Entry b P m F Fp}

theorem entry_eq (e : i.1 = j.1) (ek : i.2.val = j.2.val) : i = j := by
  rcases i with ⟨i, k⟩
  rcases j with ⟨j, l⟩
  change i = j at e
  subst j
  exact congrArg (Sigma.mk i) (Fin.ext ek)

namespace Law
variable (h : Law d Pal P F A)
local notation "V" => (cell Q m d.hm r.y u)
include h

theorem collision (hi : SlotAt Pal V i t) (hj : SlotAt Pal V j t')
    {z z' : Fin 2} (ei : u = i.1.1.pt z) (ej : u = j.1.1.pt z')
    (ex : point V i.1.1.dir z i.1.2.1 = point V j.1.1.dir z' j.1.2.1)
    (hg : |t - t'| < Pal.gap) : i = j := by
  obtain ⟨et, ed, ek⟩ := hi.clash hj hg
  rw [ed] at ex
  have ez := d.point_inj _ _ _ _ _ ex
  subst z'
  have ef : i.1.1.face z = j.1.1.face z := congrArg (fun δ => QG.Fc δ z) ed
  have el := (Link.loc (ei.symm.trans ej) ef).1
  have h1 := h.point_region i.1.1.dir z i.1.2 hi.iv
  have h2 := h.point_region j.1.1.dir z j.1.2
    (show t ∈ ivlt V (dep P m) j.1.2.2 by rw [← et]; exact hi.iv)
  rw [ed, ex] at h1
  exact entry_eq (Prod.ext el (dot_uniq (d.lattice u) h1 h2)) ek

theorem clock (s : Entry b P m F Fp → ℝ) (hs : ∀ i, InSlot Pal (stdLo d Pal i) (s i))
    (hu : u ∈ skin (b+2)) : StdClock Pal P Q V b u (stdE d Pal) s := by
  constructor
  · intro i a ha
    obtain ⟨z, rfl, rfl⟩ := (h.hit hu (hs i)).1 ha
    exact i.1.1.free_side z
  · intro i a ha
    obtain ⟨z, rfl, rfl⟩ := (h.hit hu (hs i)).1 ha
    exact h.point_edge hu (i.1.1.free_side z) _
  · intro i a ha k _
    obtain ⟨z, e, rfl⟩ := (h.hit hu (hs i)).1 ha
    exact (h.slot (hs i) e).plane k
  · intro i j hne a ha w hw ex
    obtain ⟨z, ei, rfl⟩ := (h.hit hu (hs i)).1 ha
    obtain ⟨z', ej, rfl⟩ := (h.hit hu (hs j)).1 hw
    exact le_of_not_gt (fun hg => hne (h.collision (h.slot (hs i) ei) (h.slot (hs j) ej) ei ej ex hg))

end Law
#print axioms Law.clock
end FH.QG.SH.B

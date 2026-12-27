/-
  Integer and parity balances of the ordinary spatial tiles. Positive
  sides see the signal. Negative sides see the swapped letters.
-/
import FH.SH_BReads
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF FH.Fin Finset Classical
variable {Q W : Box} {m b : ℕ} {P : Params} {r : CellRec} {Pal : Palette}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2} {A : ℝ} {u : N3}
    {d : Frame Q m b r} {s : All (Entry b P m F Fp) b r → ℝ}
    {lam l : Record} {L : List Ev} {w : ℝ → Word} {x : Tag b P m} {z : Fin 2}
    {T : Tile} {N : ℤ} {p : ZMod 2} {f : Face}

theorem view_side (N : ℤ) (π : Bool) (q : Link b) (z : Fin 2) :
    ((portLetters N π true).map (chooseSide z)).Perm
      (portLetters (if pos (q.face z) then N else -N) π (z == 0)) := by
  rcases f2 z with rfl | rfl
  · rw [q.fc0, pos_fh]
    simp [show chooseSide 0 = id from rfl]
  · rw [q.fc1, pos_fl]
    exact swap_port N π true

theorem port_sums {s : Bool} (hf : T.f.temporal = false)
    (h : ((onTile W l T).map fun a => (a.u.a, a.u.a')).Perm
      (portLetters (if pos T.f then N else -N) (decide (p = 1)) s)) :
    valAt Letter.n W l T = N ∧ valAt Letter.par W l T = p := by
  have hn := (h.map dnL).sum_eq
  have hp := (h.map dpL).sum_eq
  rw [List.map_map, port_dn] at hn
  rw [List.map_map, port_dp] at hp
  simp only [decide_eq_true_eq, QF.z2] at hp
  change onSum W l (diff Letter.n) T = _ at hn
  change onSum W l (diff Letter.par) T = _ at hp
  have neg : ∀ p : ZMod 2, -p = p := by decide
  simp only [valAt, hf, Bool.false_eq_true, if_false, hn, hp, neg]
  cases pos T.f <;> simp

namespace Reads
variable (h : Reads d Pal A lam s L)
local notation "V" => (cell Q m d.hm r.y u)
include h

theorem by_link (hu : u = x.1.pt z) (w : ℝ → Word) :
    Leaf Pal P V (layer V lam w L)
      (F x.1.dim x.1.right) (Fp x.1.dim x.1.right) (faceTile (x.1.face z) x.2) := by
  have e := (h.letters hu w).trans (view_side _ _ x.1 z)
  have ht : (faceTile (x.1.face z) x.2).f.temporal = false := x.1.lateral z
  have hs := port_sums (N := unitsN F x) (p := unitsP Fp x) ht e
  refine ⟨fun _ => ⟨⟨_, _, _, e⟩, fun _ ha => h.schedule hu ha⟩, ?_, ?_, hs.2⟩
  · intro he
    exact (Bool.false_ne_true (ht.symm.trans he)).elim
  · rw [lat_target]
    exact hs.1

theorem lateral (hf : Free b u f) (ht : f.temporal = false) (i j : Idx P m) (w : ℝ → Word) :
    Leaf Pal P V (layer V lam w L)
      (F (axis f) (plane u f)) (Fp (axis f) (plane u f)) (dotTile f i j) := by
  obtain ⟨q,z,rfl,rfl⟩ := Link.find hf ht
  rw [q.axes z F, q.axes z Fp]
  exact h.by_link (x := (q,i,j)) (z := z) rfl w

end Reads
#print axioms Reads.lateral
end FH.QG.SH.B

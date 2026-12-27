/-
  The exact integer/parity amounts on inherited faces, with outward
  signs on each of the four lateral sides and the actual seam words
  at the two time ends.
-/
import FH.SH_BRimReg
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG FH.QF FH.Fin FH.HX.Sh FH.HX.Cu Finset Classical
variable {Q : Box} {m b k : ℕ} {r : CellRec} {P : Params} {u : N3} {f : Face}
    {Pal : Palette} {lam : Record} {w : ℝ → Word} {L : List Ev}
    {d : Frame Q m b r} {a ω : ℝ} {v : V3_D} {G : Type} [AddCommGroup G]

theorem fc_axis (i j : Fin 2) : axis (QG.Fc i j) = dE i := by fin_cases i <;> fin_cases j <;> rfl
theorem fc_a1 (i j : Fin 2) : a1 (QG.Fc i j) = dE (ot i) := by fin_cases i <;> fin_cases j <;> rfl
theorem fc_a2 (i j : Fin 2) : a2 (QG.Fc i j) = 2 := by fin_cases i <;> fin_cases j <;> rfl

theorem rim_plane (i j : Fin 2) (hr : Rim b u (QG.Fc i j)) :
    plane u (QG.Fc i j) = fv i (ep (b+2) j) (u (dE (ot i))) (u 2) := by
  funext l
  rcases f2 i with rfl | rfl <;> rcases f2 j with rfl | rfl
    <;> simp [Rim, axis, pos, QG.Fc] at hr
    <;> fin_cases l
    <;> simp [plane, axis, QG.Fc, pos, fv, ep, ot, dE, QF.nx, hr]

namespace ReadRim
variable (h : ReadRim d P k lam w L u f)
local notation "V" => (cell Q m d.hm r.y u)
local notation "l" => (layer V lam w L)
local notation "g" => (coarse Q (b+2) m)
include h
theorem rim_lat_amount (e : Letter → G) (hf : f.temporal = false)
    (hw : FeetOn V l) : amount e V l f = Bd e g lam (axis f) (plane u f) := by
  obtain ⟨i, j, rfl⟩ := face_Fc hf
  have h0 := h.on (T := ⟨QG.Fc i j, 0, 0, 0⟩) rfl (by simp) (by simp)
  rw [root_side hw, emb0, root, fc_a1, fc_a2, h.out.on lam i j (h.range _) (h.range _), h.en] at h0
  rw [amount, hf, if_neg (by decide), h0, fc_axis, rim_plane _ _ h.rim]
  have he := Bd_lat e (G := g) (show 0 < b+2 by omega) lam i j (u (dE (ot i))) (u 2)
  have ep' : (g).M = b+2 := rfl
  rw [ep'] at he
  unfold diff
  rw [he]
  rcases f2 j with rfl | rfl <;> rcases f2 i with rfl | rfl <;> simp [QG.Fc, pos, sg]

theorem rim_tem_amount (e : Letter → G) (hf : f.temporal = true) :
    amount e V l f = Bd e g lam (axis f) (plane u f) := by
  have h0 := d.rim_sites h.hu h.out h.en (T := ⟨f, 0, 0, 0⟩) hf (by simp) (by simp)
  rw [emb0, root, h.out.sites hf (h.range _) (h.range _), h.en, top_sites hf] at h0
  have hx := d.rim_word h.hu h.rim hf h.lo h.hi
  rw [amount, if_pos hf]
  change (∑ x ∈ (V).sites, e (faceWord V w f x)) = _
  rw [sum_congr rfl (fun x hx' => congrArg e (hx x hx')), ← h0]
  have hr := h.rim
  cases f <;> simp [Face.temporal] at hf
  · change u 2 = 0 at hr
    simp [axis, a1, a2, Bd, plane, pos, hr]
  · simp [axis, a1, a2, Bd, plane, pos, QF.nx]

theorem fixed_amount (e : Letter → G) (hw : FeetOn V l) :
    amount e V l f = Bd e g lam (axis f) (plane u f) := by
  cases hf : f.temporal
  · exact h.rim_lat_amount e hf hw
  · exact h.rim_tem_amount e hf

theorem port (hp : PortsB Pal P a ω k v Q lam)
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2}
    (hF : Matches (b+2) (Bd Letter.n g lam) (charge Letter.n m d.hm r) F)
    (hP : Matches (b+2) (Bd Letter.par g lam) (charge Letter.par m d.hm r) Fp)
    (hw : FeetOn V l) : Port Pal P V l u f (outerAnchor hp u f) F Fp :=
  ⟨h.reg hp, (h.fixed_amount Letter.n hw).trans (h.rim.pinned hF).symm,
    (h.fixed_amount Letter.par hw).trans (h.rim.pinned hP).symm⟩
end ReadRim
#print axioms ReadRim.port
end FH.QG.SH.B

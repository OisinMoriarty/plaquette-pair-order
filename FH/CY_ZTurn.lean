/-
Transport of a matched vertex and its adjacent states. The endpoint factors telescope.
-/
import FH.CY_ZStack
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.HR FH.P FH.PA FH.CT FH.PC FH.PB FH.AR
variable {d : ℕ} [NeZero d] {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {i : Fin ω.1.1} {x : Sl d}
local notation "𝐘" => Ysy b ε hor d

variable {e : Sl d ≃ Sl d} {r : Route (FHG.tor d) (FHG.tor d)}
    {j : Fin ν.1.1}

theorem sign_turn (a : ℕ → ZMod 2) (n : ℕ) :
    (∏ i : Fin n, AR.sg (a (i.val+1) + a i.val)) = AR.sg (a n) * AR.sg (a 0) := by
  induction n with
  | zero => simp [z_sq]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ i : Fin n, AR.sg (a (i.val+1) + a i.val)) * AR.sg (a (n+1) + a n) = _
    rw [ih,z_add]
    calc
      _ = AR.sg (a (n+1)) * AR.sg (a 0) * (AR.sg (a n) * AR.sg (a n)) := by ring
      _ = _ := by rw [z_sq,mul_one]

omit [NeZero d] in
theorem sign_loop (hD : D.Good) (hw : Valid true ω) (e : Sl d ≃ Sl d) :
    (∏ i : Fin ω.1.1,
      AR.sg (supportSign (s:=FHG.tor d) b e (intoS ω i) +
             supportSign (s:=FHG.tor d) b e (fromS ω i))) = 1 := by
  simp only [supportSign,leaving hD,entering hD hw]
  exact (sign_turn (stageSign e ω) _).trans (by rw [wrap_sign hw,z_sq])

structure VertexMatch (r : Route (FHG.tor d) (FHG.tor d)) (e : Sl d ≃ Sl d)
    (ω ν : (Ysy b ε hor d).Ω) (i : Fin ω.1.1) (j : Fin ν.1.1) : Prop where
  letter : (ν.1.2.1 j).1 = r.letM (ω.1.2.1 i).1
  addresses : 𝐘.X (ω.1.2.1 i).1 ⊆ r.fr.X
  before : (ν.1.2.1 j).2.1 = relocate e (ω.1.2.1 i).2.1
  after : (ν.1.2.1 j).2.2 = relocate e (ω.1.2.1 i).2.2
  held : ∀ x, stk ν.1.2.1 ν.1.2.2 j (e x) = stk ω.1.2.1 ω.1.2.2 i x

theorem image_dec {X Y : Type} (i j : DecidableEq Y) (f : X → Y) (D : Finset X) :
    @Finset.image X Y i f D = @Finset.image X Y j f D := by
  rw [Subsingleton.elim i j]

omit [NeZero d] in
theorem VertexMatch.footprint (h : VertexMatch r e ω ν i j)
    (hD : D.Good) (he : r.fr.u = e) :
    𝐘.X (ν.1.2.1 j).1 = (𝐘.X (ω.1.2.1 i).1).image e := by
  rw [h.letter]
  refine (translate_matrix (D:=D) (l:=(ω.1.2.1 i).1) hD he h.addresses ε hor).1.trans ?_
  exact image_dec _ _ _ _

omit [NeZero d] in
theorem VertexMatch.install_eq (h : VertexMatch r e ω ν i j)
    (hD : D.Good) (he : r.fr.u = e) (α : Sl d → b.Λ) :
    install ν j (relocate e α) = relocate e (install ω i α) := by
  funext z
  obtain ⟨x,rfl⟩ := e.surjective z
  rw [relocate_at,install,install,h.footprint hD he,relocate_at,h.held]
  simp only [Finset.mem_image,Equiv.apply_eq_iff_eq,exists_eq_right]

#print axioms sign_loop
#print axioms VertexMatch.install_eq
end FH.CY.GT

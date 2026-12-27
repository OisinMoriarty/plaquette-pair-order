/-
FH.S8_Seams. Choose matching words on the two time seams.
An exterior site absorbs the low layer's parity constraint.
-/
import FH.S8_Flow
noncomputable section
namespace FH.S8
open FH FH.HX.Cu FH.QG
open Classical
variable {ι : Type} {Q D W : Box} {B : ι → Box}

theorem adjust {R : Finset Site} {x : Site} (h : x ∈ R) (w : Word) (p : ZMod 2) :
    ∃ w' : Word, parity R w' = p ∧ ∀ y, y ≠ x → w' y = w y := by
  have rep : ∀ z : ZMod 2, ∃ a : Letter, a.par = z := by
    intro z
    have k : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases k z with rfl|rfl
    · exact ⟨.e,rfl⟩
    · exact ⟨.s,rfl⟩
  obtain ⟨a,ha⟩ := rep (p - parity R w + (w x).par)
  refine ⟨Function.update w x a,?_,fun _ ne => Function.update_of_ne ne _ _⟩
  rw [(R7.count_upd h _).2,ha]
  ring

theorem Sites.stitch (h : Sites Q B) (f : ι → Word) :
    ∃ v : Word, ∀ i, ∀ x ∈ (B i).sites, v x = f i x := by
  refine ⟨fun x => if hx : x ∈ Q.sites then f (h.cov x hx).choose x else .e, ?_⟩
  intro i x hx
  have t := h.sub i hx
  dsimp only
  rw [dif_pos t,h.dis _ i x (h.cov x t).choose_spec hx]

theorem same_par {R : Finset Site} {w v : Word} (h : ∀ x ∈ R, w x = v x) :
    parity R w = parity R v :=
  Finset.sum_congr rfl (fun x hx => congrArg Letter.par (h x hx))

variable [Nonempty ι]

theorem Rows.seams (h : Rows Q D (pair W B)) (hc : ∀ i, 1 ≤ (B i).sites.card)
    (u w w' : Word) (L : List Action) (hw : parity W.sites w = parity W.sites w')
    (empty : clip W L = []) :
    ∃ a b, (∀ x ∈ W.sites, a x = w x) ∧ (∀ x ∈ W.sites, b x = w' x) ∧
      netParity D (slice D L u a) = 0 ∧
      ∀ i, netParity (pair W B i) (slice (pair W B i) L a b) = 0 := by
  let j := Classical.arbitrary ι
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (hc j)
  have xd : x ∈ D.sites := by rw [h.low];exact h.sites.sub (some j) hx
  have xw : x ∉ W.sites := fun h' => by cases h.sites.dis (some j) none x hx h'
  obtain ⟨a,ha,ea⟩ := adjust xd w (parity D.sites u + charge (clip D L))
  have aw : ∀ y ∈ W.sites, a y = w y := fun y hy => ea y (fun yx => xw (yx ▸ hy))
  have exists_v : ∀ i, ∃ v : Word, parity (B i).sites v = parity (B i).sites a + charge (clip (B i) L) := by
    intro i
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (hc i)
    obtain ⟨v,hv,-⟩ := adjust hz a (parity (B i).sites a + charge (clip (B i) L))
    exact ⟨v,hv⟩
  choose v hv using exists_v
  obtain ⟨b,be⟩ := h.sites.stitch (pair w' v)
  have bw : ∀ y ∈ W.sites, b y = w' y := be none
  refine ⟨a,b,aw,bw,?_,?_⟩
  · change parity D.sites a - parity D.sites u - charge (clip D L) = 0
    rw [ha];ring
  · rintro (_|i)
    · change parity W.sites b - parity W.sites a - charge (clip W L) = 0
      rw [same_par bw,same_par aw,hw,empty];simp [charge]
    · change parity (B i).sites b - parity (B i).sites a - charge (clip (B i) L) = 0
      have bi : ∀ y ∈ (B i).sites, b y = v i y := be (some i)
      rw [same_par bi,hv];ring

#print axioms Rows.seams
end FH.S8

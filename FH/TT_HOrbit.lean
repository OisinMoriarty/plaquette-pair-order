/-
TT: copy of FH.CY_HOrbit with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
An explicit witness for transported primitive configurations at every ordered clock.
-/
import FH.TT_HValid
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.HI FH.P FH.PA FH.PB FH.AR FH.CT
variable {d J n : ℕ} {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
  {ω ν : (Ysy b ε hor d).Ω} {x : Sl d}
  {c : Fin (J+1)} {j : Fin (n+1)} {u : Fin n → ℝ}
local notation "𝐘" => Ysy b ε hor d

variable {a : Board d} {w : (Ysy b ε hor d).V}
    {v : Fin n → (Ysy b ε hor d).V} {η : Sl d → Option b.Λ}

structure Orbit (a : Board d) (c : Fin (J+1)) (ω ν : (Ysy b ε hor d).Ω) : Prop where
  hw : Valid true ω
  hu : Periodic J ω.2
  eq : a.transport c ω = ν

theorem Orbit.valid (h : Orbit a c ω ν) (hD : D.Good) : Valid true ν :=
  h.eq ▸ carry_valid hD a c (splitIndex c ω.2)
    (v:=ω.1.2.1) (η:=ω.1.2.2) (u:=ω.2) h.hw

theorem Orbit.periodic (h : Orbit a c ω ν) : Periodic J ν.2 := by
  rw [← h.eq]
  exact (h.hu.slice c).spin.good

theorem Orbit.rev (h : Orbit a c ω ν) (hD : D.Good) : Orbit a.rev (other c) ν ω :=
  ⟨h.valid hD,h.periodic,h.eq ▸ transport_back hD a c h.hw h.hu⟩

theorem Orbit.matching (h : Orbit a c ω ν) (hD : D.Good) :
    ∃ q : Fin ω.1.1 ≃ Fin ν.1.1, ∀ i, ν.2 (q i) = turn c (ω.2 i) ∧
      VertexMatch a.route a.site ω ν i (q i) := by
  rw [← h.eq]
  have hh := h.hu.slice c
  exact ⟨advance (splitIndex c ω.2),fun i => ⟨hh.clock i,
    match_all hD a c _ (v:=ω.1.2.1) (η:=ω.1.2.2) (u:=ω.2) h.hw i⟩⟩

theorem Orbit.value (h : Orbit a c ω ν) (hD : D.Good) {t : ℝ}
    (ht : 0 ≤ t ∧ t < J) (x : Sl d) : stt ν (turn c t) (a.site x) = stt ω t x := by
  rw [← h.eq]
  exact carry_time hD a (h.hu.slice c) (v:=ω.1.2.1) (η:=ω.1.2.2) h.hw ht x

theorem Orbit.signs [NeZero d] (h : Orbit a c ω ν) (hD : D.Good) (y : Fld) :
    ∏ i, signedVertex ν y i = ∏ i, signedVertex ω y i := by
  obtain ⟨q,hq⟩ := h.matching hD
  exact signed_cycle (e:=a.site) (r:=a.route) hD rfl h.hw (h.valid hD) q
    (fun i => (hq i).2) y

theorem Orbit.price (h : Orbit a c ω ν) (hD : D.Good) :
    ∏ i, priceVertex ν i = ∏ i, priceVertex ω i := by
  obtain ⟨q,hq⟩ := h.matching hD
  rw [← Equiv.prod_comp q]
  exact Finset.prod_congr rfl fun i _ => (hq i).2.price hD rfl

#print axioms Orbit.rev
#print axioms Orbit.signs
end FH.CY.GT

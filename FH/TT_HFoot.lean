/-
TT: copy of FH.CY_HFoot with offset and carried renamed (spinOffset, heldAt): the originals clash with
FH.CY_GAnchor and FH.CY_QHit, hence with the top theorem. Nothing else is changed.
-/
/-
The torus footprint and the nonzero tilted density transport on every good clock.
-/
import FH.TT_HSlab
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

variable {Z : Finset (Sl d × Fin J)} {i : Fin J} {t : ℝ} {P : Params} {κ g : ℝ}

theorem Board.nodes_back (a : Board d) (c : Fin (J+1)) (x : Sl d × Fin J) :
    a.rev.nodes (other c) (a.nodes c x) = x := by
  rw [Board.nodes,Board.nodes,advance_other];exact Equiv.symm_apply_apply (a.nodes c) x

theorem Orbit.forth (h : Orbit a c ω ν) (hD : D.Good) {z : Sl d × Fin J}
    (hz : z ∈ foot 1 J ω) : a.nodes c z ∈ foot 1 J ν := by
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
  rcases (Finset.mem_filter.mp hz).2 with v|v
  · exact Or.inl (h.vertex_foot hD _ _ v)
  exact Or.inr (v.trans_eq (h.slab hD z.1 z.2).symm)

theorem Orbit.footprint (h : Orbit a c ω ν) (hD : D.Good) :
    foot 1 J ν = a.image c (foot 1 J ω) := by
  ext z
  obtain ⟨z,rfl⟩ := (a.nodes c).surjective z
  rw [Board.image,Finset.mem_map]
  constructor
  · intro hz
    have hh := (h.rev hD).forth hD hz
    rw [Board.nodes_back] at hh
    exact ⟨_,hh,rfl⟩
  rintro ⟨w,hw,he⟩
  rw [← he]
  exact h.forth hD hw

theorem Orbit.cfg (h : Orbit a c ω ν) (hD : D.Good) (hz : foot 1 J ω = Z) :
    PB.cfg b ε hor d J (a.image c Z) ν :=
  ⟨h.valid hD,h.periodic.1,by rw [h.footprint hD,hz]⟩

theorem Orbit.noTicks (h : Orbit a c ω ν) : PB.NoTicks ν :=
  fun i => (h.periodic.2 i).neq

theorem Orbit.density (h : Orbit a c ω ν) (hD : D.Good) (μ κ Cs gt : ℝ)
    (Z : Finset (Sl d × Fin J)) :
    ENNReal.ofReal (jet μ (J*1) ν) * ENNReal.ofReal (AR.tilt κ Cs 1 gt J (a.image c Z) ν) =
    ENNReal.ofReal (jet μ (J*1) ω) * ENNReal.ofReal (AR.tilt κ Cs 1 gt J Z ω) := by
  rw [h.jet_eq hD,h.tilt_eq hD]

#print axioms Orbit.footprint
#print axioms Orbit.density
end FH.CY.GT

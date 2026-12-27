/-
  The normalized free ordered-simplex law and its exact support, including the post-action convention and the absence of pins.
-/
import FH.SH_JRegister
import FH.SH_UNormalize
import FH.J11_Function
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}

def density (S : State) (b : V3_D) (Q : Box) (lam : Record) (fl : FreeList) :=
  weight S.P 0 b (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed fl.2.1 fl.2.2

abbrev FreeLaw (S : State) (b : V3_D) (Q : Box) (lam : Record) :=
  Law Q (density S b Q lam) (Zfree S b .open_ Q lam)

theorem free_law (h : J14.Sample P₀ c S Q a b lam C) (hp : J13.Press S D Cp) (hu : Q.s ≤ D) :
    FreeLaw S b Q lam := by
  obtain ⟨Φ,hΦ⟩ := h.rep
  have he : F8.Large Q Q.s := ⟨h.cube.s1.ge,h.cube.s2.ge,h.cube.s3.ge⟩
  exact ⟨fun _ ev => J11.weight_meas hΦ _ _ _ ev,J9.hist_one _ _ _ _,
    (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (Real.exp_pos _)) h.mass).ne',
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hp _ h.size hu _ h.tilt _ he _ h.wall)⟩

theorem empty_graph (Q : Box) : GraphOk Q Graph.empty := by
  constructor <;> intro i <;> exact Fin.elim0 i

theorem free_pure (h : FreeLaw S b Q lam) (hw : Unrestricted 16 Q lam) :
    Tr.Pure h.mean (watch S.P Q lam) := by
  refine ⟨⟨empty_graph _,fun a ha => (tidy_wall hw a ha).2,?_,?_⟩,rfl,?_⟩
  · exact fun fl hl => (FH.Fin.weight_ne hl.2).1
  · intro fl hl
    obtain ⟨v,hv,-⟩ := (FH.Fin.weight_ne hl.2).2.1
    refine ⟨v,?_⟩
    change run (allActs (presG Q (tidy lam) Graph.empty) fl.2.1 fl.2.2) lam.wlo = some v
    rwa [tidy_pres]
  · intro fl hl i
    have hv := (FH.Fin.weight_ne hl.2).2.2 i
    cases he : fl.2.2 i with
    | move => rfl
    | pin => simp [he,amplitude] at hv

theorem free_eq (h : FreeLaw S b Q lam) (f : List Ev → ℝ≥0∞) :
    h.mean.E (fun fl => f (eventsOf fl)) * Zfree S b .open_ Q lam =
      hist S b Q lam f := h.normalize _

#print axioms free_law
#print axioms free_pure
#print axioms free_eq
end FH.QG.SH.Avg

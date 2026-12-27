/-
At a fixed side length and for a fixed filling, removing the seam and all
ties with an event removes a null set of displacements. No joint assumption
on the distribution of the path and the pass indicator is needed.
-/
import FH.Trials_Arc
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}

def Typical (Q : Box) (J : ℕ) (ω : Hs d) : Prop :=
  md J Q.t0 ≠ 0 ∧ md J Q.t1 ≠ 0 ∧ ∀ i, md J Q.t1 ≠ ω.2 i

theorem md_ae (J : ℕ) [NeZero J] (b u t : ℝ) :
    ∀ᵐ w : ℝ ∂volume, md J (b+w+u) ≠ t := by
  let D := Set.range fun i : ℤ => t - J*(i:ℝ) - b - u
  have hD : volume D = 0 := (Set.countable_range _).measure_zero _
  have hh : ∀ᵐ w : ℝ ∂volume, w ∉ D := by simpa [ae_iff] using hD
  filter_upwards [hh] with w hw
  intro he
  obtain ⟨i,hi⟩ := md_ex (J:=J) (b+w+u)
  exact hw ⟨i,by linarith⟩

omit [NeZero d] in
theorem typical (J : ℕ) [NeZero J] (ω : Hs d) (ph : Phase) (a : V3) (u : ℝ) (hu : 0 < u) :
    ∀ᵐ w ∂volume.restrict (FHG.cubeS (1/8) u), Typical (FHG.cand ph a u w) J ω := by
  have h : ∀ᵐ w : ℝ ∂volume, md J (a.2.2+w-u/2) ≠ 0 ∧ md J (a.2.2+w-u/2+u) ≠ 0 ∧
      ∀ i, md J (a.2.2+w-u/2+u) ≠ ω.2 i := by
    have ha : ∀ᵐ w : ℝ ∂volume, ∀ i, md J (a.2.2+w+u/2) ≠ ω.2 i :=
      ae_all_iff.mpr fun i => md_ae J _ _ _
    filter_upwards [md_ae J a.2.2 (-(u/2)) 0,md_ae J a.2.2 (u/2) 0,ha] with w h₁ h₂ h₃
    rw [show a.2.2+w-u/2+u = a.2.2+w+u/2 by ring,sub_eq_add_neg]
    exact ⟨h₁,h₂,h₃⟩
  apply ae_restrict_of_ae
  simp only [Typical,Box.t1,FHG.cand,if_pos hu]
  exact (Measure.quasiMeasurePreserving_snd (μ:= (volume : Measure ℝ))
    (ν:= (volume : Measure (ℝ × ℝ)))).ae
    ((Measure.quasiMeasurePreserving_snd (μ:= (volume : Measure ℝ)) (ν:= (volume : Measure ℝ))).ae h)

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.typical


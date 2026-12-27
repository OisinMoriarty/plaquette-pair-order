/-
The torus partition function on the same legal-event index, with the fixed edge field separated.
-/
import FH.CY_GCollect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

open FH.AR (Simp simp_meas)
open FHG (THist weightT skewF)
variable {Φ : FHG.MPot} {A : HB d J → ℝ≥0∞} {B : FHG.THist → ℝ≥0∞}

omit [NeZero d] in
theorem simplex_time (d : ℕ) (n : ℕ) : simplex (tbox d J) n = Simp n J := by
  ext u
  have l : (tbox d J).t1 = J := by
    change (0:ℝ) + (tbox d J).len = J
    rw [zero_add];exact if_pos (NeZero.pos _)
  change StrictMono u ∧ (∀ i, (0:ℝ) < u i ∧ u i < (tbox d J).t1) ↔ _
  rw [l]
  exact and_comm

def torTerm (P : Params) (g : ℝ) (f : FHG.Fld) (Φ : FHG.MPot) (d J : ℕ)
    (Γ : FHG.Graph) (B : FHG.THist → ℝ≥0∞) : Integrand d := fun w _ ev ts =>
  let H := trial d J w Γ ts ev
  er (g ^ charged Γ) * (weightT P g f Φ H * B H)

omit [NeZero d] in
theorem torIntegral (P : Params) (g : ℝ) (f : FHG.Fld) (Φ : FHG.MPot) (d : ℕ)
    (Γ : FHG.Graph) (B : FHG.THist → ℝ≥0∞) :
    FHG.ZT P g f Φ d J Γ B = er (Real.exp (FHG.edgeXT Γ f.vec)) *
      collect J (torTerm P g f Φ d J Γ B) := by
  let H := fun (w : PA.KT d) (n : ℕ) (ev : Fin n → EvT d) ts =>
    let h := trial d J w Γ ts ev
    weightT P g f Φ h * B h
  rw [show collect J (torTerm P g f Φ d J Γ B) = er (g ^ charged Γ) * collect J H from
    (collect_mul H _ _).symm]
  rw [← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_comm (Real.exp _),FHG.ZT]
  congr 1
  refine Finset.sum_congr rfl fun w _ => tsum_congr fun n => ?_
  let B' (ev : Fin n → FreeEvent) (ts : Fin n → ℝ) :=
    let h : FHG.THist := ⟨d,J,FHG.perW w,Γ,⟨n,ts,ev⟩⟩
    weightT P g f Φ h * B h
  have inj : Function.Injective fun (ev : Fin n → EvT d) i => (ev i).1 :=
    fun _ _ hab => funext fun i => Subtype.ext (congrFun hab i)
  rw [simplex_time,← inj.tsum_eq (f:=fun ev => ∫⁻ ts in Simp n J, B' ev ts),tsum_fintype]
  · rfl
  intro ev hev
  have h : ∀ i, FHG.okT d (ev i) := by
    by_contra hc
    refine hev ((setLIntegral_congr_fun (simp_meas n J) fun ts _ => ?_).trans lintegral_zero)
    dsimp [B',weightT]
    rw [if_neg (fun h => hc h.1),zero_mul]
  exact ⟨fun i => ⟨ev i,evo_mem.mpr (h i)⟩,rfl⟩

#print axioms torIntegral
end FH.CY.GT

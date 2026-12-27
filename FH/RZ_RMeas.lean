/-
FH/CY_RMeas for the restricted class of exteriors (no free pin at g = 0). The proof is that of the original.
Path cost and measurability on the ambient torus path space.
-/
import FH.RZ_RThrough
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RZ.GT
open FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6
open FHG (tcells)
open FH.R4 (kap)
variable {d J : ℕ} [NeZero d] [NeZero J]
  {z x y w : Cell} {X Y : Finset Cell} {v : Pl d × Fin J} {T : Finset (Pl d × Fin J)}

variable {f : Finset (Pl d × Fin J) → ℝ} {H : FHG.THist} {Φ : FHG.MPot}

open FHG (V3)
variable {a : V3} {R S : ℝ} {C : Finset (RC d J)}

variable {P : Params} {hor : Bool} {g : ℝ} {c : Cst} {R₀ : ℝ} {i : ℕ}
  {U : Pot (pmC d J P hor)} {ω : HB d J} {G : Finset (MkB d J)} {Y₀ : Fld}

open FH.RiskH.Prim
variable {Γ : FHG.Graph}
attribute [local irreducible] FHG.cps

open FH.RiskH.Part FH.RiskH.NP.Part FH.RiskH.NP.General
variable {b : FHG.Fld}

variable {A : Finset (RC d J) → chosen g d J → chosen g d J → Prop}

variable {D : FH.HI.Local} {B : SBas D} {ε κ : ℝ}

variable {mG : MeasurableSpace (Finset (MkB d J))} {K : CbB d J → chosen g d J → ℕ}
  {ok : Finset (RC d J) → Finset (MkB d J) → Prop} {C₅ : ℝ}
  {ρ₀ ρ₁ Ct ct Λ : ℝ} {rk : FHG.RankRule}


theorem clip_plan
    (hc : c.Ok) (h1 : 1 ≤ R₀) (hU : FH.C.C17 c R₀ i (pot (chosen g d J) U))
    (hp : PotOkC A c R₀ i (pot (chosen g d J) U)) (hy : ‖Y₀‖ ≤ c.del R₀ i)
    (refl : ∀ X w, A X w w)
    (hne : ∀ a, (U.sup a).Nonempty)
    (hs : ∀ a, Tight d J (hul (d:=d) (J:=J) (U.sup a)))
    (hR : 28672*c.C4 ≤ R₀) (B : SBas D) (ε κ : ℝ) :
    Estimate (clipped g U) Y₀ (Spn (famC (F0B B ε P hor d J κ g))) := by
  refine ⟨clip_account (g:=g) hc h1 hU hp hy hne hs,
    fun ω => clip_through (g:=g) hc h1 hU hp hy hR ω ∅,?_⟩
  intro G hG ω
  have h4 : 1 ≤ c.C4 := hc.pos.2.2.2.2
  have e := clip_cost (g:=g) hc h1 hU hp hy refl hne (by linarith) G (spn_univ hG) ω
  have h := (Complex.re_le_norm _).trans e
  rw [Complex.sub_re] at h
  exact sub_le_iff_le_add'.mp h

theorem clip_meas (hM : Mod6 (model g d J P hor) mG K ok g A c C₅ R₀)
    (hp : PotOkC A c R₀ i (pot (chosen g d J) U)) (hne : ∀ a, (U.sup a).Nonempty)
    (hs : |b.s| ≤ 1/2) (hh : b.hor = hor) :
    DataMeas P hor b (clipped g U) := by
  intro G
  letI : MeasurableSpace (ML (model g d J P hor)) := mG
  have ht : Measurable (fun ω : HB d J => (clipped g U).tot (FH.W.cx b) ω G) := by
    have hm : Measurable (fun ω : chosen g d J => U.tot (FH.W.cx b) ω.1 G) :=
      (FH.PF.CN.tot_meas hM hp hne (FH.W.cx b)).comp (measurable_id.prodMk measurable_const)
    have he := hm.dite (measurable_const (a:=(0:ℂ))) (cover g d J P hor).ms
    simpa only [clip_tot,dite_eq_ite] using he
  have hw : Measurable (fun ω : HB d J => FH.PD.wR P d J b ω.1) :=
    (FH.PD.wR_meas P d J b).comp measurable_subtype_coe
  simp only [total_eq hh hs,total]
  exact hw.ennreal_ofReal.mul (Real.measurable_exp.comp
    (Complex.measurable_re.comp ht)).ennreal_ofReal

#print axioms clip_meas
end FH.RZ.GT

/-
Transfer of the common-clock coupling to the previously established
simple-clock model. No mass is lost under either conditional law.
-/
import FH.Lens_Wall
import FH.Clip_NP_General_Keep
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

open FH.RiskH.NP.General FH.RiskH.General
open Filter Topology
abbrev Ret (g : ℝ) (d J : ℕ) [NeZero d] := ↥(chosen g d J)

variable (Q G) (e : ExB d J)

def draw (η : Ret g d J) (z : Clock Q J d) : Ret g d J :=
  if h : put η.1 Q G e z ∈ chosen g d J then ⟨_,h⟩ else η

theorem draw_m (η : Ret g d J) : Measurable (draw Q G e η) := by
  have m : MeasurableSet (chosen g d J) := measurable_subtype_coe (Fine.ms g)
  apply (MeasurableEmbedding.subtype_coe m).measurable_comp_iff.mp
  have h : (Subtype.val ∘ draw Q G e η) = fun z =>
      if put η.1 Q G e z ∈ chosen g d J then put η.1 Q G e z else η.1 := by
    funext z
    simp only [Function.comp_apply,draw]
    split <;> rfl
  rw [h]
  exact Measurable.ite (put_m Q G e _ m) (put_m Q G e _) measurable_const

theorem chosen_ae {e : ExB d J} (η : Ret g d J)
    (hm : Rok Q e) (he : good g e) :
    ∀ᵐ z ∂μ P g Q G e, put η.1 Q G e z ∈ chosen g d J := by
  refine ae_of_ae_map (put_m _ _ _ _).aemeasurable ?_
  rw [map_put _ _ _ _ P g hm]
  exact (fine_iff P g Q G e).mono fun _ h => h.mpr he

theorem map_draw {e : ExB d J} (η : Ret g d J) (hm : Rok Q e) (he : good g e) :
    (μ P g Q G e).map (draw Q G e η) =
      (kerC P g Q G e).comap (Subtype.val : Ret g d J → HB d J) := by
  have m : MeasurableSet (chosen g d J) := measurable_subtype_coe (Fine.ms g)
  have h := MeasurableEmbedding.subtype_coe m
  have ha : (Subtype.val ∘ draw Q G e η) =ᵐ[μ P g Q G e] put η.1 Q G e :=
    (chosen_ae Q G η hm he).mono (fun z hz => by simp [draw,hz])
  have eq : Measure.map Subtype.val ((μ P g Q G e).map (draw Q G e η)) = kerC P g Q G e := by
    rw [Measure.map_map measurable_subtype_coe (draw_m Q G e η), Measure.map_congr ha]
    exact map_put _ _ _ _ P g hm
  rw [← eq,h.comap_map]

variable {Q G}
variable (P : Params) (g : ℝ) {a a' : Ret g d J}
  (hl : Q.len < J) (hQ : Clear J Q T) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
  (hX : cls' (d:=d) (J:=J) Q ⊆ X) (H : Compare X T a.1 a'.1)
  (G₁ G₂ : Finset (MkB d J))
include hl hQ hG hX H

theorem redraw (η : Ret g d J) :
    (μ P g Q G (extC Q a.1.1 G₁)).map (draw Q G (extC Q a'.1.1 G₂) η) =
    (kerC P g Q G (extC Q a'.1.1 G₂)).comap (Subtype.val : Ret g d J → HB d J) := by
  rw [equal P g hl hQ hG hX H G₁ G₂]
  exact map_draw _ _ _ (Rok_ext _ a'.1 _) (Fine.ext a'.2 _ _)

theorem draws (η η' : Ret g d J) :
    ∀ᵐ z ∂μ P g Q G (extC Q a.1.1 G₁),
      Both Q X T (draw Q G (extC Q a.1.1 G₁) η z).1
        (draw Q G (extC Q a'.1.1 G₂) η' z).1 := by
  have ha := chosen_ae (P:=P) (g:=g) Q G η (Rok_ext Q a.1 G₁) (Fine.ext a.2 _ _)
  have hb := chosen_ae (P:=P) (g:=g) Q G η' (Rok_ext Q a'.1 G₂) (Fine.ext a'.2 _ _)
  rw [← equal P g hl hQ hG hX H G₁ G₂] at hb
  filter_upwards [ha,hb,paired P g hl hQ hG hX H G₁ G₂ η.1 η'.1] with z h k l
  simp only [draw,dif_pos h,dif_pos k]
  exact l

end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.redraw
#print axioms FH.RiskH.NP.Lens.draws

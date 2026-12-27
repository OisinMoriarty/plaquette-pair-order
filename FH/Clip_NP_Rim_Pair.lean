/-
The base conditional histories on simple free clocks are coupled using the
same unnormalized law, including the full Din weight and endpoint tests.
-/
import FH.Rim_Glu
import FH.Clip_NP_Lens_Draw
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Rim
open FH.RiskH.Rim
open Lens General FH.RiskH.Lens FH.RiskH.General
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X D : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

def Related (Q : Box) (D : Finset (RC d J)) (ω ω' : HB d J) : Prop :=
  Interior Q ω ω' ∧ FH.RiskH.Rim.Face Q D ω ω'

section
variable (P : Params) (g : ℝ)
  (hl : Q.len < J) (hQ : Clear J Q T) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
  (H : FH.RiskH.Rim.Face Q D ω ω')
  (G₁ G₂ : Finset (MkB d J))
include hl hQ hG H

theorem same_cost (z : Clock Q J d) (hz : z.2 ∈ Ti Q J z.1.1.1) :
    cost P g Q G (extC Q ω.1 G₁) z = cost P g Q G (extC Q ω'.1 G₂) z := by
  obtain ⟨c,t⟩ := z
  have ht : ∀ i, inT Q J (t i) := hz.2
  unfold cost Kf path
  dsimp only [Pi.one_apply,mul_one]
  by_cases h : Can J (glu Q G (extC Q ω.1 G₁) c t) ∧ Kin Q J (extC Q ω.1 G₁).1
      (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)
  · obtain ⟨hc', k', _, v⟩ := glu_loc hl hQ hG H (G₂:=G₂) c ht h.1 h.2
    rw [if_pos h,if_pos ⟨hc',k'⟩,mul_one,mul_one]
    refine Din_loc P g h.1 hc' (fun a ha => ?_) v
    rw [mem_glu,mem_glu]
    exact or_congr ⟨fun m => absurd ha ((Rok_ext Q ω G₁).out a m),
      fun m => absurd ha ((Rok_ext Q ω' G₂).out a m)⟩ Iff.rfl
  · rw [if_neg h,if_neg fun h' => h ?_]
    obtain ⟨hc,k,_,_⟩ := glu_loc hl hQ hG H.symm (G₂:=G₁) c ht h'.1 h'.2
    exact ⟨hc,k⟩

theorem equal :
    μ P g Q G (extC Q ω.1 G₁) = μ P g Q G (extC Q ω'.1 G₂) :=
  withDensity_congr_ae ((clocks_ae Q).mono (same_cost P g hl hQ hG H G₁ G₂))

theorem transport (η : HB d J) :
    (μ P g Q G (extC Q ω.1 G₁)).map (put η Q G (extC Q ω'.1 G₂)) =
      kerC P g Q G (extC Q ω'.1 G₂) := by
  rw [equal P g hl hQ hG H G₁ G₂]
  exact map_put _ _ _ η P g (Rok_ext _ _ _)

theorem paired (η η' : HB d J) :
    ∀ᵐ z ∂μ P g Q G (extC Q ω.1 G₁),
      Related Q D (put η Q G (extC Q ω.1 G₁) z) (put η' Q G (extC Q ω'.1 G₂) z) := by
  filter_upwards [available Q G (extC Q ω.1 G₁) P g] with z hz
  obtain ⟨hc',_,a,_⟩ := glu_loc hl hQ hG H (G₂:=G₂) z.1 hz.1.2 hz.2.1 hz.2.2
  change Can J (path Q G (extC Q ω'.1 G₂) z) at hc'
  unfold put
  rw [dif_pos hz.2.1,dif_pos hc']
  exact a

end

#print axioms transport
#print axioms paired
variable (P : Params) (g : ℝ) {a a' : Ret g d J}
  (hl : Q.len < J) (hQ : Clear J Q T) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
  (H : FH.RiskH.Rim.Face Q D a.1 a'.1)
  (G₁ G₂ : Finset (MkB d J))
include hl hQ hG H

theorem redraw (η : Ret g d J) :
    (μ P g Q G (extC Q a.1.1 G₁)).map (draw Q G (extC Q a'.1.1 G₂) η) =
    (kerC P g Q G (extC Q a'.1.1 G₂)).comap (Subtype.val : Ret g d J → HB d J) := by
  rw [equal P g hl hQ hG H G₁ G₂]
  exact map_draw _ _ _ (Rok_ext _ a'.1 _) (Fine.ext a'.2 _ _)

theorem draws (η η' : Ret g d J) :
    ∀ᵐ z ∂μ P g Q G (extC Q a.1.1 G₁),
      Related Q D (draw Q G (extC Q a.1.1 G₁) η z).1
        (draw Q G (extC Q a'.1.1 G₂) η' z).1 := by
  have ha := chosen_ae (P:=P) (g:=g) Q G η (Rok_ext Q a.1 G₁) (Fine.ext a.2 _ _)
  have hb := chosen_ae (P:=P) (g:=g) Q G η' (Rok_ext Q a'.1 G₂) (Fine.ext a'.2 _ _)
  rw [← equal P g hl hQ hG H G₁ G₂] at hb
  filter_upwards [ha,hb,paired P g hl hQ hG H G₁ G₂ η.1 η'.1] with z h k l
  simp only [draw,dif_pos h,dif_pos k]
  exact l

end FH.RiskH.NP.Rim
#print axioms FH.RiskH.NP.Rim.redraw
#print axioms FH.RiskH.NP.Rim.draws

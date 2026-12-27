/-
The weighted clock law agrees exactly for two exterior choices with the
same visible moves and the same selected endpoint letters. Its two
pushforwards realize the original conditional laws. No estimate or
measure normalization is used.
-/
import FH.Lens_Sample
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

variable (P : Params) (g : ℝ)
  (hl : Q.len < J) (hQ : Clear J Q T) (hG : ∀ z ∈ G, 0 < dep Q z.cell)
  (hX : cls' (d:=d) (J:=J) Q ⊆ X) (H : Compare X T ω ω')
  (G₁ G₂ : Finset (MkB d J))
include hl hQ hG hX H

theorem same_cost (z : Clock Q J d) (hz : z.2 ∈ Ti Q J z.1.1.1) :
    cost P g Q G (extC Q ω.1 G₁) z = cost P g Q G (extC Q ω'.1 G₂) z := by
  obtain ⟨c,t⟩ := z
  have ht : ∀ i, inT Q J (t i) := hz.2
  unfold cost Kf path
  dsimp only [Pi.one_apply,mul_one]
  by_cases h : Can J (glu Q G (extC Q ω.1 G₁) c t) ∧ Kin Q J (extC Q ω.1 G₁).1
      (extC Q ω.1 G₁).2.1 (glu Q G (extC Q ω.1 G₁) c t)
  · obtain ⟨hc', k', _, v⟩ := glu_loc hl hQ hG hX H (G₂:=G₂) c ht h.1 h.2
    rw [if_pos h,if_pos ⟨hc',k'⟩,mul_one,mul_one]
    refine Din_loc P g h.1 hc' (fun a ha => ?_) v
    rw [mem_glu,mem_glu]
    exact or_congr ⟨fun m => absurd ha ((Rok_ext Q ω G₁).out a m),
      fun m => absurd ha ((Rok_ext Q ω' G₂).out a m)⟩ Iff.rfl
  · rw [if_neg h,if_neg fun h' => h ?_]
    obtain ⟨hc,k,_,_⟩ := glu_loc hl hQ hG hX H.symm (G₂:=G₁) c ht h'.1 h'.2
    exact ⟨hc,k⟩

theorem equal :
    μ P g Q G (extC Q ω.1 G₁) = μ P g Q G (extC Q ω'.1 G₂) :=
  withDensity_congr_ae ((clocks_ae Q).mono (same_cost P g hl hQ hG hX H G₁ G₂))

theorem transport (η : HB d J) :
    (μ P g Q G (extC Q ω.1 G₁)).map (put η Q G (extC Q ω'.1 G₂)) =
      kerC P g Q G (extC Q ω'.1 G₂) := by
  rw [equal P g hl hQ hG hX H G₁ G₂]
  exact map_put _ _ _ η P g (Rok_ext _ _ _)

theorem paired (η η' : HB d J) :
    ∀ᵐ z ∂μ P g Q G (extC Q ω.1 G₁),
      Both Q X T (put η Q G (extC Q ω.1 G₁) z) (put η' Q G (extC Q ω'.1 G₂) z) := by
  filter_upwards [available Q G (extC Q ω.1 G₁) P g] with z hz
  obtain ⟨hc',_,a,_⟩ := glu_loc hl hQ hG hX H (G₂:=G₂) z.1 hz.1.2 hz.2.1 hz.2.2
  change Can J (path Q G (extC Q ω'.1 G₂) z) at hc'
  unfold put
  rw [dif_pos hz.2.1,dif_pos hc']
  exact a

theorem identical (η : HB d J) {F : HB d J → ℂ}
    (mF : Measurable F) (eq : ∀ a b, Both Q X T a b → F a = F b) :
    ∫ z, F z ∂kerC P g Q G (extC Q ω.1 G₁) =
    ∫ z, F z ∂kerC P g Q G (extC Q ω'.1 G₂) := by
  rw [← map_put _ _ _ η P g (Rok_ext Q ω G₁),← transport P g hl hQ hG hX H G₁ G₂ η,
    integral_map (put_m _ _ _ η).aemeasurable mF.aestronglyMeasurable,
    integral_map (put_m _ _ _ η).aemeasurable mF.aestronglyMeasurable]
  exact integral_congr_ae ((paired P g hl hQ hG hX H G₁ G₂ η η).mono fun _ h => eq _ _ h)

end FH.RiskH.Lens
#print axioms FH.RiskH.Lens.transport
#print axioms FH.RiskH.Lens.paired
#print axioms FH.RiskH.Lens.identical

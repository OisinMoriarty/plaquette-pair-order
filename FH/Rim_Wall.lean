/-
The external wall record is unchanged, hence also the actual admission test.
-/
import FH.Rim_Face
import FH.Lens_Wall
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Rim
open General Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X D : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

theorem rcB_loc {Q : Box} (hQ : Clear J Q T) {ω ω' : HB d J} (H : Face Q D ω ω') (G₁ G₂ : Finset (MkB d J)) : rcB Q (extC Q ω.1 G₁) = rcB Q (extC Q ω'.1 G₂) := by
  classical
  have w0 : (extC Q ω.1 G₁).1 = (extC Q ω'.1 G₂).1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (H.words hQ x).1
    · rfl
  have w1 : (extC Q ω.1 G₁).2.1 = (extC Q ω'.1 G₂).2.1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (H.words hQ x).2
    · rfl
  let p : ℝ × Ac d → Bool := fun a => decide (inT Q J a.1 ∧ ∃ u ∈ uo a.2, inS Q u.1)
  have R := Rok_ext Q ω G₁; have R' := Rok_ext Q ω' G₂
  have fl : (acs (extC Q ω.1 G₁).2.2.1).filter p = (acs (extC Q ω'.1 G₂).2.2.1).filter p := srt_eq ((srt_pw R.can).filter _) ((srt_pw R'.can).filter _) fun a => by
    rw [List.mem_filter, List.mem_filter, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl, ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) rfl]
    by_cases hp : p a = true
    · rw [show a ∈ acs ω.1 ↔ a ∈ acs ω'.1 from H.inside _ _ (of_decide_eq_true hp).1]
    · simp [hp]
  unfold rcB recT
  dsimp only
  rw [w0, w1]
  congr 1
  rw [flat_filt _ p (fun a ha => ?_) (acs (extC Q ω.1 G₁).2.2.1), flat_filt _ p (fun a ha => ?_) (acs (extC Q ω'.1 G₂).2.2.1), fl]
  all_goals
    split_ifs with k
    · refine List.flatMap_eq_nil_iff.2 fun u hu => ?_
      have hS : ¬ inS Q u.1 := fun h => by have := of_decide_eq_false ha; exact this ⟨k.1, u, hu, h⟩
      have : (Q.sites.toList.filter fun z => decide (tp d z = u.1)) = [] := List.filter_eq_nil_iff.2 fun z hz h => hS ((inS_iff Q _).2 ⟨z, Finset.mem_toList.1 hz, of_decide_eq_true h⟩)
      rw [this]; rfl
    · rfl

theorem admission (P : Params) (g : ℝ) (hQ : Clear J Q T)
    (H : Face Q D ω ω') (G : Finset (MkB d J)) :
    adC P g Q (extC Q ω.1 G) = adC P g Q (extC Q ω'.1 G) := by
  unfold adC
  rw [rcB_loc hQ H G G,and_iff_right (Rok_ext Q ω G),and_iff_right (Rok_ext Q ω' G)]
  rfl

end FH.RiskH.Rim
#print axioms FH.RiskH.Rim.admission

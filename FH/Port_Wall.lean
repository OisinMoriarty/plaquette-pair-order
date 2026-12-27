/-
Only the two record letters are read at the temporal faces.
-/
import FH.Port_Glu
import FH.Lens_Wall
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Port
open Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

theorem rcB_loc {Q : Box} {X : Finset (RC d J)} (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : Compare X T ω ω') (he : Ends Q ω ω') (G₁ G₂ : Finset (MkB d J)) : rcB Q (extC Q ω.1 G₁) = rcB Q (extC Q ω'.1 G₂) := by
  classical
  have w0 : (extC Q ω.1 G₁).1 = (extC Q ω'.1 G₂).1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (he x h).1
    · rfl
  have w1 : (extC Q ω.1 G₁).2.1 = (extC Q ω'.1 G₂).2.1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (he x h).2
    · rfl
  let p : ℝ × Ac d → Bool := fun a => decide (inT Q J a.1 ∧ ∃ u ∈ uo a.2, inS Q u.1)
  have R := Rok_ext Q ω G₁; have R' := Rok_ext Q ω' G₂
  have fl : (acs (extC Q ω.1 G₁).2.2.1).filter p = (acs (extC Q ω'.1 G₂).2.2.1).filter p := srt_eq ((srt_pw R.can).filter _) ((srt_pw R'.can).filter _) fun a => by
    rw [List.mem_filter, List.mem_filter, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl, ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) rfl]
    have tm : ∀ {ω : HB d J}, a ∈ acs ω.1 → 0 < a.1 ∧ a.1 < J := fun {ω} h => by
      obtain ⟨i, hi⟩ := FH.R5.mem_acs.1 h; rw [← hi]; exact ω.2.tm i
    have key : ∀ {ω ω' : HB d J}, Compare X T ω ω' → p a = true → ¬ inA Q J a → a ∈ acs ω.1 → a ∈ acs ω'.1 := fun {ω ω'} H hp hout h => by
      obtain ⟨h1, u, hu, h2⟩ := of_decide_eq_true hp
      have t := tm h
      exact (H.act u.1 a.1 t.1 t.2 (hX (FH.R5.cell_in t.1 t.2 h2 h1)) a.2 (crossing h hout h1 u hu h2) ⟨u, hu, rfl⟩).1 h
    exact ⟨fun h => ⟨⟨key H h.2 h.1.2 h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨key H.symm h.2 h.1.2 h.1.1, h.1.2⟩, h.2⟩⟩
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

theorem admission (P : Params) (g : ℝ)
    (hX : cls' (d:=d) (J:=J) Q ⊆ X) (H : Compare X T ω ω') (he : Ends Q ω ω') (G : Finset (MkB d J)) :
    adC P g Q (extC Q ω.1 G) = adC P g Q (extC Q ω'.1 G) := by
  unfold adC
  rw [rcB_loc hX H he G G,and_iff_right (Rok_ext Q ω G),and_iff_right (Rok_ext Q ω' G)]
  rfl

end FH.RiskH.Port
#print axioms FH.RiskH.Port.admission

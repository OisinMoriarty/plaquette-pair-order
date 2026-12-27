/-
FH.R6_LocR: **admission reads the cells of the cube** (`locC : Loc6`) and the whole group `Lx6` for `pmC` (`lxC`). No axioms, no `sorry`.
-/
import FH.R6_Loc
import FH.R6_Net
import FH.R6_Cls
import FH.R5_PM
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma flat_filt {α β : Type} (f : α → List β) (p : α → Bool) (h : ∀ a, p a = false → f a = []) (l : List α) : l.flatMap f = (l.filter p).flatMap f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases m : p a = true
    · rw [List.filter_cons_of_pos m, List.flatMap_cons, List.flatMap_cons, ih]
    · rw [List.filter_cons_of_neg m, List.flatMap_cons, h a (by simpa using m), ih]; rfl
theorem rcB_loc {Q : Box} (hl : Q.len < J) {X : Finset (RC d J)} (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : agB X ω ω') (G₁ G₂ : Finset (MkB d J)) : rcB Q (extC Q ω.1 G₁) = rcB Q (extC Q ω'.1 G₂) := by
  classical
  have w0 : (extC Q ω.1 G₁).1 = (extC Q ω'.1 G₂).1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (words hl hX H h).1
    · rfl
  have w1 : (extC Q ω.1 G₁).2.1 = (extC Q ω'.1 G₂).2.1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (words hl hX H h).2
    · rfl
  let p : ℝ × Ac d → Bool := fun a => decide (inT Q J a.1 ∧ ∃ u ∈ uo a.2, inS Q u.1)
  have R := Rok_ext Q ω G₁; have R' := Rok_ext Q ω' G₂
  have fl : (acs (extC Q ω.1 G₁).2.2.1).filter p = (acs (extC Q ω'.1 G₂).2.2.1).filter p := srt_eq ((srt_pw R.can).filter _) ((srt_pw R'.can).filter _) fun a => by
    rw [List.mem_filter, List.mem_filter, ext_acs (J := J) (Q := Q) (e := extC Q ω.1 G₁) rfl, ext_acs (J := J) (Q := Q) (e := extC Q ω'.1 G₂) rfl]
    have tm : ∀ {ω : HB d J}, a ∈ acs ω.1 → 0 < a.1 ∧ a.1 < J := fun {ω} h => by
      obtain ⟨i, hi⟩ := FH.R5.mem_acs.1 h; rw [← hi]; exact ω.2.tm i
    have key : ∀ {ω ω' : HB d J}, agB X ω ω' → p a = true → a ∈ acs ω.1 → a ∈ acs ω'.1 := fun {ω ω'} H hp h => by
      obtain ⟨h1, u, hu, h2⟩ := of_decide_eq_true hp
      have t := tm h
      exact ((H.1 u.1 a.1 t.1 t.2 (hX (FH.R5.cell_in t.1 t.2 h2 h1))).2 a.2 ⟨u, hu, rfl⟩).1 h
    exact ⟨fun h => ⟨⟨key H h.2 h.1.1, h.1.2⟩, h.2⟩, fun h => ⟨⟨key (agB.symm' H) h.2 h.1.1, h.1.2⟩, h.2⟩⟩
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
lemma len_lt (Q : CbB d J) : Q.1.len < J := by
  obtain ⟨Q, hcu, s1, hsd, hsJ, hL⟩ := Q
  show Q.len < J; rw [hcu.2.2.2]; linarith
theorem locC (P : Params) (hor : Bool) (g : ℝ) : Loc6 (pmC d J P hor) g agB := by
  classical
  rintro Q X ⟨ω, G₁⟩ ⟨ω', G₂⟩ hX ⟨H, hG⟩
  have hX' : cls' (d := d) (J := J) Q.1 ⊆ X := hX
  have hl := len_lt Q
  have H' : agB X ω ω' := H
  have hG' : (G₁.filter fun z : MkB d J => z.cell ∈ X) = G₂.filter fun z : MkB d J => z.cell ∈ X := by convert hG
  have pl : ∀ {ω ω' : HB d J} {G₁ G₂ : Finset (MkB d J)}, (G₁.filter fun z : MkB d J => z.cell ∈ X) = (G₂.filter fun z : MkB d J => z.cell ∈ X) → plB Q.1 (extC Q.1 ω.1 G₁) → plB Q.1 (extC Q.1 ω'.1 G₂) := fun {ω ω' G₁ G₂} e h z hz he hc => by
    have hz' := Finset.mem_filter.1 hz
    have : z ∈ G₁.filter fun z : MkB d J => z.cell ∈ X := by rw [e]; exact Finset.mem_filter.2 ⟨hz'.1, hX' hc⟩
    exact h z (Finset.mem_filter.2 ⟨(Finset.mem_filter.1 this).1, hz'.2⟩) he hc
  show (adC P g Q.1 (extC Q.1 ω.1 G₁)) = adC P g Q.1 (extC Q.1 ω'.1 G₂)
  refine propext ⟨fun h => ⟨Rok_ext _ _ _, pl hG' h.2.1, ?_⟩, fun h => ⟨Rok_ext _ _ _, pl hG'.symm h.2.1, ?_⟩⟩
  · rw [← rcB_loc hl hX' H' G₁ G₂]; exact h.2.2
  · rw [rcB_loc hl hX' H' G₁ G₂]; exact h.2.2
theorem lxC (P : Params) (hor : Bool) (g : ℝ) : Lx6 (pmC d J P hor) g agB where
  amono X X' ω ω' h H := FH.R5.amonoB X X' ω ω' h H
  arefl X ω := FH.R5.areflB X ω
  wiloc Q X y ω ω' hX H := FH.R5.wilocB P hor Q X y ω ω' hX H
  kloc Q X G p q hX hG H F mF hF := klocC P g (len_lt Q) hG hX H.1 p.2 q.2 mF hF
end FH.R6
#print axioms FH.R6.locC
#print axioms FH.R6.lxC

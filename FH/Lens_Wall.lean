/-
The entire interior tilt, wall record and admission indicator survive
the comparison. A single-site move or prescribed unit has trivial tilt
and never contributes a half action to an exterior wall.
-/
import FH.Lens_Pair
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Lens
open Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}
variable {X : Finset (RC d J)} {G G₁ G₂ : Finset (MkB d J)}
  {T : Set ℝ} {ω ω' : HB d J}

open FH.R5 (acs_inj mem_acs cell_in)
theorem wilocB (P : Params) (hor : Bool) (Q : (pmB d P hor J).Cb) (X : Finset (pmB d P hor J).Cell) (y : C.Fld) (ω ω' : (pmB d P hor J).Hist) (hQ : (pmB d P hor J).cells Q ⊆ X) (H : Both Q.1 X T ω ω') :
    (pmB d P hor J).wi Q y ω = (pmB d P hor J).wi Q y ω' := by
  classical
  show wiT Q.1 P hor J y ω.1 = wiT Q.1 P hor J y ω'.1
  have hQ' : cls' (d := d) (J := J) Q.1 ⊆ X := hQ
  let f : ℝ × Ac d → ℂ := fun a => if inA Q.1 J a then ta hor y a.2 else 1
  have pr : ∀ ω : HB d J, (∏ i, if inA Q.1 J (ω.1.2 i, ω.1.1.2.2 i) then ta hor y (ω.1.1.2.2 i) else 1) = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a := fun ω => by
    rw [Finset.prod_image fun i _ j _ h => acs_inj ω h]
  -- an action with a factor has a unit in the cube
  have uni : ∀ {ω : HB d J} {a}, a ∈ acs ω.1 → f a ≠ 1 → (0 < a.1 ∧ a.1 < J) ∧ ∃ u ∈ uo a.2, cellR (u.1, a.1) ∈ X := by
    intro ω a ha hf
    obtain ⟨i, hi⟩ := mem_acs.1 ha
    have tm := ω.2.tm i
    have ia : inA Q.1 J a := by by_contra h; exact hf (if_neg h)
    have e1 : a.1 = ω.1.2 i := by rw [← hi]
    rw [← e1] at tm
    refine ⟨tm, ?_⟩
    obtain ⟨t, b⟩ := a
    cases b with
    | inr p => exact absurd (show f (t, Sum.inr p) = 1 by show (if _ then ta hor y (Sum.inr p) else 1) = 1; rw [if_pos ia]; rfl) hf
    | inl e =>
      obtain ⟨u, hu⟩ : ∃ u, u ∈ uo (Sum.inl e : Ac d) := by
        unfold uo; obtain ⟨e, he⟩ := e
        cases e <;> exact ⟨_, List.mem_map_of_mem List.mem_cons_self⟩
      exact ⟨u, hu, hQ' (cell_in tm.1 tm.2 (ia.2 u hu) ia.1)⟩
  have sub : ∀ {ω ω' : HB d J}, Compare X T ω ω' → ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)), f a = ∏ a ∈ Finset.univ.image (fun i => (ω.1.2 i, ω.1.1.2.2 i)) ∪ Finset.univ.image (fun i => (ω'.1.2 i, ω'.1.1.2.2 i)), f a := fun {ω ω'} H => by
    refine Finset.prod_subset Finset.subset_union_left fun a ha hn => ?_
    by_contra hf
    have ha' : a ∈ acs ω'.1 := by
      rcases Finset.mem_union.1 ha with h | h
      · exact absurd h hn
      · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h; exact mem_acs.2 ⟨i, hi⟩
    obtain ⟨tm, u, hu, hc⟩ := uni ha' hf
    have free : isMv a.2 = true := by
      obtain ⟨t,b⟩ := a
      cases b with
      | inl e =>
        obtain ⟨e,he⟩ := e
        cases e
        · rfl
        · apply False.elim
          apply hf
          simp [f,ta,dpl,FHG.skw]
      | inr p => exact absurd (by simp [f,ta] : f (t,Sum.inr p) = 1) hf
    have := (H.act u.1 a.1 tm.1 tm.2 hc a.2 free ⟨u, hu, rfl⟩).2 ha'
    obtain ⟨i, hi⟩ := mem_acs.1 this
    exact hn (Finset.mem_image.2 ⟨i, Finset.mem_univ _, hi⟩)
  have H' := H.2.symm
  have oc : ocR J ω.1 (fun x t => inS Q.1 x ∧ inT Q.1 J t) = ocR J ω'.1 (fun x t => inS Q.1 x ∧ inT Q.1 J t) := by
    unfold ocR
    refine Finset.sum_congr rfl fun x _ => intervalIntegral.integral_congr_ae ?_
    have : ∀ᵐ t : ℝ, t ≠ J := by simp [ae_iff, measure_singleton]
    filter_upwards [this] with t ht hI
    rw [Set.uIoc_of_le (Nat.cast_nonneg _)] at hI
    split_ifs with h
    · rw [(H.1.wd x t h.1 h.2 hI.1 (lt_of_le_of_ne hI.2 ht)).1]
    · rfl
  unfold wiT
  rw [pr ω, pr ω', oc, sub H.2, sub H', Finset.union_comm]


theorem rcB_loc {Q : Box} (hQ : Clear J Q T) {X : Finset (RC d J)} (hX : cls' (d := d) (J := J) Q ⊆ X) {ω ω' : HB d J} (H : Compare X T ω ω') (G₁ G₂ : Finset (MkB d J)) : rcB Q (extC Q ω.1 G₁) = rcB Q (extC Q ω'.1 G₂) := by
  classical
  have w0 : (extC Q ω.1 G₁).1 = (extC Q ω'.1 G₂).1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (words hX hQ H h).1
    · rfl
  have w1 : (extC Q ω.1 G₁).2.1 = (extC Q ω'.1 G₂).2.1 := by
    funext x; show (if inS Q x then _ else _) = if inS Q x then _ else _
    split_ifs with h
    · exact (words hX hQ H h).2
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

theorem admission (P : Params) (g : ℝ) (hQ : Clear J Q T)
    (hX : cls' (d:=d) (J:=J) Q ⊆ X) (H : Compare X T ω ω') (G : Finset (MkB d J)) :
    adC P g Q (extC Q ω.1 G) = adC P g Q (extC Q ω'.1 G) := by
  unfold adC
  rw [rcB_loc hQ hX H G G,and_iff_right (Rok_ext Q ω G),and_iff_right (Rok_ext Q ω' G)]
  rfl

theorem flag (P : Params) (g : ℝ) (hor : Bool) (V : CbB d J) (hQ : Clear J V.1 T)
    (hX : cls' (d:=d) (J:=J) V.1 ⊆ X) (H : Compare X T ω ω') (G : Finset (MkB d J)) :
    (pmC d J P hor).I g V ω G = (pmC d J P hor).I g V ω' G := by
  change (if adC P g V.1 (extC V.1 ω.1 G) then (1:ℝ) else 0) =
    if adC P g V.1 (extC V.1 ω'.1 G) then (1:ℝ) else 0
  rw [admission P g hQ hX H]

end FH.RiskH.Lens
#print axioms FH.RiskH.Lens.wilocB
#print axioms FH.RiskH.Lens.flag

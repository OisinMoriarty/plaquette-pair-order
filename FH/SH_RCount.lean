/-
  Reassemble unsigned action counts one face at a time. Raw and
  standard faces may be measured at different levels.
-/
import FH.SH_RCap
noncomputable section
namespace FH.QG.SH.R
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
variable {P : Params} {c : DConst} {Pal : Palette} {Q W : Box} {lam r : Record}
    {I : Finset Face} {u : Face → ℝ} {q h δ x D : ℝ} {v : V8}

open Finset

theorem indic_length (l : List Action) (f : Face) :
    (l.filter fun a => a.f = f).length = (l.map (A.indic f)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a.f = f <;> simp [A.indic,h] at ih ⊢ <;> omega

theorem top_length (hf : FeetOn Q lam) (f : Face) :
    KP Q lam (FH.X.top f) = (lam.acts.map (A.indic f)).sum := by
  rw [KP,FH.X.top,B.root_side hf]
  exact indic_length _ _

theorem faces_length (hf : FeetOn Q lam) :
    (lam.acts.length:ℝ) = ∑ f, (KP Q lam (FH.X.top f) : ℝ) := by
  have he : (fun b => ∑ f : Face, A.indic f b) = (fun _ : Action => (1:ℕ)) := by
    funext b
    simp [A.indic]
  simp only [top_length hf]
  rw [← Nat.cast_sum,← sum_list_comm,he]
  simp

theorem face_weight (hq : Q.OnLattice) (hf : FeetOn Q lam) (f : Face) (j : ℕ) (C : ℝ)
    (h : ∀ T ∈ tilesAt j, T.f = f → (KP Q lam T : ℝ) ≤ C * T.width Q ^ 2) :
    (KP Q lam (FH.X.top f):ℝ) ≤ C * Q.s ^ 2 := by
  rw [top_length hf,← onSum_level hq lam hf _ j,sum_tilesAt]
  simp only [A.indic_tile]
  rw [sum_eq_single_of_mem f (mem_univ _)]
  · simp only [if_true,Nat.cast_sum]
    calc
      _ ≤ ∑ _k ∈ range (2 ^ j) ×ˢ range (2 ^ j), C * (Q.s / 2 ^ j)^2 := by
        refine sum_le_sum fun k hk => h _ ?_ rfl
        obtain ⟨h1,h2⟩ := mem_product.1 hk
        exact mem_tilesAt_D.2 ⟨rfl,mem_range.1 h1,mem_range.1 h2⟩
      _ = _ := by
        rw [sum_const, card_product,card_range,nsmul_eq_mul]
        push_cast
        field_simp
  · intro f' _ hn
    simp [hn]


theorem Setup.std_count (H : Setup Pal P c Q lam h δ x D) (n : Node Pal P c Q lam h x D W r I u)
    {f : Face} (hf : f ∉ I) : (KP W r (FH.X.top f):ℝ) ≤ W.s^2 / 500 := by
  have hh := face_weight n.near.1 n.feet f (lastLevel P.B W.s) (1/500)
    (fun T hT he => by linarith only [H.standard_leaf n hT (he ▸ hf)])
  linarith only [hh]

#print axioms Setup.std_count
end FH.QG.SH.R

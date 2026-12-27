/-
Attainment matters here. An upper bound on a natural-number infimum alone
does not supply a flow if its defining set is empty.
-/
import FH.Wire_Swap
import FH.R6_Flw
open MeasureTheory FH.C FH.PA FH.PB FH.HI FH.AR
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Wire
open FH.R6 FH.RiskH.Prim Classical
variable {d J : ℕ} [NeZero d] [NeZero J]
variable {D : Local} {b : SBas D} {ε : ℝ} {hor : Bool}
variable {Z : Finset (Sl d × Fin J)} {ω : (Ysy b ε hor d).Ω} {χ : Bool}
variable {G : Finset (MkB d J)}

open Matrix FH.P
variable {l : Lt (FHG.tor d)} {β α : Sl d → b.Λ}

def internal (X : Finset (Sl d)) (φ : Bd (FHG.tor d) → ℤ) :=
  ∀ e, φ e ≠ 0 → bfs e ∈ X ∧ bsn e ∈ X

def mass (φ : Bd (FHG.tor d) → ℤ) := ∑ e, (φ e).natAbs

def changeN (b : SBas D) (l : Lt (FHG.tor d)) (β α : Sl d → b.Λ) (x : Sl d) :=
  b.nu' (β x) - b.nu' (α x) - l.src

omit [NeZero d] in
theorem attain {X : Finset (Sl d)} {f : Sl d → ℤ}
    (h : ∃ φ : Bd (FHG.tor d) → ℤ, internal X φ ∧ ∀ x ∈ X, dv φ x = f x) :
    ∃ φ, internal X φ ∧ mass φ = flw d X f ∧ ∀ x ∈ X, dv φ x = f x := by
  let S : Set ℕ := {n | ∃ φ, internal X φ ∧ mass φ = n ∧ ∀ x ∈ X, dv φ x = f x}
  have he : sInf S = flw d X f := by unfold S flw dv internal mass;congr!
  rw [← he]
  obtain ⟨φ,hφ,hf⟩ := h
  exact Nat.sInf_mem (show S.Nonempty from ⟨_,φ,hφ,rfl,hf⟩)

omit [NeZero d] in
theorem pin_change (hD : D.Good) (off : ∀ x, x ∉ l.X D → α x = b.lab .e ∧ β x = b.lab .e)
    (hn : sit b (FHG.tor d) (l.mat D ε hor) β α ≠ 0) (hl : ¬ Lt.np l) :
    ∀ x ∈ l.X D, changeN b l β α x = 0 := by
  have he := let_up hD b ε hor l hn
  rcases l with a | p | e | p | p | p | p | p
  all_goals first | exact absurd trivial hl | skip
  intro x hx
  have hX : Lt.X D (.inr (.inr (.inr (.inr (.inr (.inl p))))) : Lt (FHG.tor d)) = {p.1} := rfl
  rw [hX] at hx off
  obtain rfl := Finset.mem_singleton.mp hx
  have hv : (∑ y : Sl d, (b.nu' (β y) - b.nu' (α y))) = b.nu' (β p.1) - b.nu' (α p.1) :=
    Finset.sum_eq_single p.1 (fun y _ hy => by
      obtain ⟨ha,hb⟩ := off y (by rwa [Finset.mem_singleton])
      rw [hb,ha,sub_self]) (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hv
  unfold changeN
  rw [← hv]
  exact sub_eq_zero.mpr (sub_eq_of_eq_add' he)

omit [NeZero d] in
theorem flow (hD : D.Good) (off : ∀ x, x ∉ l.X D → α x = b.lab .e ∧ β x = b.lab .e)
    (hn : sit b (FHG.tor d) (l.mat D ε hor) β α ≠ 0) :
    ∃ φ, internal (l.X D) φ ∧ mass φ = flw d (l.X D) (changeN b l β α) ∧
      ∀ x ∈ l.X D, dv φ x = changeN b l β α x := by
  apply attain (d:=d)
  by_cases hl : Lt.np l
  swap
  · refine ⟨fun _ => 0,fun _ h => absurd rfl h,fun x hx => ?_⟩
    rw [pin_change hD off hn hl x hx]
    simp [dv]
  have hz : l.src = 0 := by
    rcases l with a | p | e | p | p | p | p | p
    all_goals first | rfl | exact hl.elim
  rw [sit_ap] at hn
  obtain ⟨q,_,hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨p,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hq
  have hb := left_ne_zero_of_mul (left_ne_zero_of_mul hp)
  have ha := right_ne_zero_of_mul hp
  obtain ⟨φ,hφ,_,hdiv⟩ := (mat_f hD ε hor l hl).1 p q
    (right_ne_zero_of_mul (left_ne_zero_of_mul hp))
  refine ⟨φ,hφ,fun x _ => ?_⟩
  have hw (γ : (FHG.tor d).V → b.Λ) (p) (h : wv b γ p ≠ 0) :
      b.nu' (γ x) = nup (p.1 x) + nup (p.2 x) - 2 :=
    (b.hnu _ _ (fun h₀ => h (Finset.prod_eq_zero (Finset.mem_univ x) h₀))).symm
  have hz' : PA.Ks (FHG.tor d) p * wv (s:=FHG.tor d) b β p ≠ 0 := fun h => hb (by rw [h,star_zero])
  rw [hdiv,changeN,hz,hw β p (right_ne_zero_of_mul hz'),hw α q (right_ne_zero_of_mul ha)]
  push_cast
  ring
end FH.RiskH.Wire
#print axioms FH.RiskH.Wire.flow


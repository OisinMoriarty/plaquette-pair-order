/-
RQ_Swap. The exchange of the two pairs for the terms 3 and 4 of (H22), as FH/I6_Swap.lean for 7, 8, 9, 10: exactly, for every m,
  T4 m 3 = T4 m 2        (u{1,2} A R' against u{0,3} R A').
Hence `ItemAV 3` follows from `ItemAV 2` with the same V, and `NeedAt (SAV 3)` from `NeedAt (SAV 2)`.
-/
import FH.I6_Swap
import FH.V84K_WireItems

open MeasureTheory Filter Topology FH.HI
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.RQ.Swap
open Classical Function FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.V84S FH.I6
open FH.V84R (nm Sub)
open FH.C86Q FH.Q84.Need

section jets
variable {α : Type} [Fintype α] {A B : Jet α} {p q : Fin 4 → α → ℂ} {φ : α ≃ α}
theorem ren2 (φ : α ≃ α) (a b : α) : Sw.ren ex φ (update (update vacant 1 (some a)) 2 (some b)) =
    update (update vacant 0 (some (φ b))) 3 (some (φ a)) := by
  funext i; fin_cases i <;> simp [Sw.ren, I6.ex, vacant, update]
theorem ex03 (h : Sw.Re ex φ A B) (hq : ∀ i a, q i (φ a) = p (ex i) a) : blk q A {0,3} = blk p B {1,2} := by
  rw [Sw.blk_two _ (by decide), Sw.blk_two _ (by decide)]
  rw [← Equiv.sum_comp φ]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a b => p 1 a * (p 2 b * B (update (update vacant 1 (some a)) 2 (some b))))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hq, hq, ← h, ren2]
  change p 2 b * (p 1 a * _) = _
  ring
end jets

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

theorem swap32 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (s s' : Bool) (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) :
    I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 3 γ = I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s' s e' e l k 2 γ := by
  let r := Readout.sample (J := J) (u4 J m s s' k l) (u4_mem J m s s' k l)
  let r' := Readout.sample (J := J) (u4 J m s' s l k) (u4_mem J m s' s l k)
  let F := Fin (m^2) × E
  let ρ' := cutO d ρ (bin J (m^2))
  let τ' := cutV b ε hor d τ (bin J (m^2))
  have hs : Sub r ρ' τ' r' ρ' τ' (fun t => !t) (id : F → F) :=
    ⟨fun t f => congrArg (fun x => ((f x : ℝ) : ℂ)) (u4_flip m s s' k l t), fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  have hφ : (flip (Pl d) F : Coord Bool (Pl d) F → _) = nm (fun t => !t) id := by
    funext x; rcases x with ⟨t,x⟩ | x <;> rfl
  have h : Sw.Re ex (flip (Pl d) F) ((potN b ε P hor d J c R₀ r' ρ' τ' N).on Finset.univ γ ∅)
      ((potN b ε P hor d J c R₀ r ρ' τ' N).on Finset.univ γ ∅) := by
    rw [hφ]; exact (Sw.re_pot (π := ex) (P := P) (c := c) (R₀ := R₀) hs N).on Finset.univ γ ∅
  let p := p4 (d := d) (f e) (f e') (a e) (a e') k l
  let q := p4 (d := d) (f e') (f e) (a e') (a e) l k
  have pt' (k : Fin (m^2)) (i : E) (x) : ptest (d := d) k i (flip (Pl d) F x) = ptest k i x := by
    rcases x with ⟨t,x⟩ | x <;> rfl
  have rw' (g : HI.Site d → ℝ) (t : Bool) (x) : V84Z.row (E := F) g (!t) (flip (Pl d) F x) = V84Z.row g t x := by
    rcases x with ⟨t',x⟩ | x
    · change V84Z.row g (!t) (.inl (!t',x)) = V84Z.row g t (.inl (t',x))
      cases t <;> cases t' <;> simp [V84Z.row]
    · rfl
  have hq : ∀ i x, q i (flip (Pl d) F x) = p (ex i) x := by
    intro i x
    fin_cases i
    · exact pt' l (a e') x
    · exact rw' (f e') true x
    · exact pt' k (a e) x
    · exact rw' (f e) false x
  have sl' (i : Fin 4) (g : F → ℂ) : V84Z.sl (q i) g = V84Z.sl (p (ex i)) g := by
    unfold V84Z.sl; exact Finset.sum_congr rfl fun x _ => by rw [← hq]; rfl
  have rd' (i : Fin 4) : rd (q i) (dens d J r' γ) = rd (p (ex i)) (dens d J r γ) := by
    unfold rd
    rw [← Equiv.sum_comp (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool)]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← hq]
    congr 1
    exact hs.read t _
  change blk p _ {1,2} * (∑ i, V84Z.sl (p 0) (V84Z.slope d J ρ' γ i) + blk p _ {0}) * (rd (p 3) (dens d J r γ) + blk p _ {3} + -(o e':ℂ)) =
      blk q _ {0,3} * (rd (q 1) (dens d J r' γ) + blk q _ {1} + -(o e':ℂ)) * (∑ i, V84Z.sl (q 2) (V84Z.slope d J ρ' γ i) + blk q _ {2})
  rw [ex03 h hq, ex1 h hq 1, ex1 h hq 2, rd' 1]
  simp only [sl']
  change _ * (_ + blk p _ {0}) * (rd (p 3) _ + blk p _ {3} + _) = _ * (rd (p 3) _ + blk p _ {3} + _) * (_ + blk p _ {0})
  exact mul_right_comm _ _ _

/-- **T4 m 3 = T4 m 2** -/
theorem T4_32 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) :
    T4 b ε P hor (J := J) c R₀ ρ τ N f o a m 3 = T4 b ε P hor (J := J) c R₀ ρ τ N f o a m 2 :=
  T4_ex f o a m fun s s' e e' k l γ => swap32 f o a m s s' e e' k l γ

theorem av_32 [Countable (FH.C86Q.Lab' b ε P hor d J c R₀ N)] {q : FH.C86Q.Couplings b ε hor d} {h₂ : 2 ≤ d}
    {B : J86.Book d J (FH.C86Q.Lab' b ε P hor d J c R₀ N)} {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {cs : J86D.Join.Costs} {a : Link d → E}
    (h : V84K.ItemAV q h₂ B f o cs a ρ τ 2) : V84K.ItemAV q h₂ B f o cs a ρ τ 3 := fun γ hγ =>
  (h γ hγ).mono fun m hm dv => by rw [T4_32]; exact hm dv
end FH.RQ.Swap

namespace FH.RQ
open FH.V84KW FH.PA FH.PB FH.R6 FH.HI
/-- **SAV 3 from SAV 2 at the call sites** -/
theorem sav3_of [FHGR.U.Item3] {D : Local} {rk : FHG.RankRule} {b : SBas D} {cst : FH.PA.CstF} {hor : Bool}
    (h : NeedAt rk b cst hor (SAV (D := D) 2)) : NeedAt rk b cst hor (SAV (D := D) 3) :=
  h.mono fun b ε P hor L J _ _ c R₀ N h₂ B g d cs k => by
    haveI : Countable (FH.C86Q.Lab' b ε P hor L J c R₀ N) := FH.C86Q.lab_countable
    exact Swap.av_32 k
end FH.RQ
#print axioms FH.RQ.Swap.T4_32
#print axioms FH.RQ.sav3_of

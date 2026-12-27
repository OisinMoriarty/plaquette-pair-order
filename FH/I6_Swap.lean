/-
I6_Swap. The exchange of the two pairs in (H22): exactly, for every m,
  T4 m 9 = T4 m 8   and   T4 m 7 = T4 m 6.
Hence `ItemAVV 9` follows from `ItemAVV 8` (its predicate does not see n) and
`Item7` from `Item6` (transposed kernel).
-/
import FH.V84K_Items

open MeasureTheory Filter Topology FH.HI
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace FH.I6
open Classical Function FH.PA FH.PB FH.R6 FH.AR FH.C FH.W13 FH.W13.Slot FH.C86Z FH.W13.Interface FH.V84Z FH.V84S
open FH.V84R (nm Sub)
open FH.C86Q FH.Q84.Need

section jets
variable {α : Type} [Fintype α]
theorem blk_three (p : Fin 4 → α → ℂ) {i j k : Fin 4} (hij : i < j) (hjk : j < k) (X : Jet α) :
    blk p X {i,j,k} = ∑ a, ∑ b, ∑ c, p i a * p j b * p k c * X (update (update (update vacant i (some a)) j (some b)) k (some c)) := by
  unfold blk
  rw [show (List.finRange 4).filter (· ∈ ({i,j,k} : Finset (Fin 4))) = [i,j,k] by revert i j k; decide]
  change probe (p i) i (probe (p j) j (probe (p k) k X)) vacant = _
  have hik := hij.trans hjk
  unfold probe
  rw [if_pos (show (vacant : Slot α) i = none from rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos (by simp [hij.ne', vacant]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [if_pos (by simp [hik.ne', hjk.ne', vacant]), Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ => by ring

/-- the exchange of the pairs -/
def ex : Equiv.Perm (Fin 4) := ⟨![2,3,0,1], ![2,3,0,1], by decide, by decide⟩

variable {A B : Jet α} {p q : Fin 4 → α → ℂ} {φ : α ≃ α}
theorem ren3 (φ : α ≃ α) (a b c : α) : Sw.ren ex φ (update (update (update vacant 0 (some a)) 2 (some b)) 3 (some c)) =
    update (update (update vacant 0 (some (φ b))) 1 (some (φ c))) 2 (some (φ a)) := by
  funext i; fin_cases i <;> simp [Sw.ren, ex, vacant, update]
theorem ren3' (φ : α ≃ α) (a b c : α) : Sw.ren ex φ (update (update (update vacant 1 (some a)) 2 (some b)) 3 (some c)) =
    update (update (update vacant 0 (some (φ b))) 1 (some (φ c))) 3 (some (φ a)) := by
  funext i; fin_cases i <;> simp [Sw.ren, ex, vacant, update]

theorem re3 (φ : α ≃ α) (g : α → α → α → ℂ) : ∑ a, ∑ b, ∑ c, g a b c = ∑ a, ∑ b, ∑ c, g (φ a) (φ b) (φ c) := by
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp φ]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp φ]

theorem ex1 (h : Sw.Re ex φ A B) (hq : ∀ i a, q i (φ a) = p (ex i) a) (i : Fin 4) : blk q A {i} = blk p B {ex i} :=
  Sw.Re.blk1 h φ.injective rfl (hq i) fun b hb => absurd ⟨φ.symm b, by simp⟩ hb
theorem ex012 (h : Sw.Re ex φ A B) (hq : ∀ i a, q i (φ a) = p (ex i) a) : blk q A {0,1,2} = blk p B {0,2,3} := by
  rw [blk_three _ (by decide) (by decide), blk_three _ (by decide) (by decide), re3 φ]
  rw [show (∑ a, ∑ b, ∑ c, p 0 a * p 2 b * p 3 c * B (update (update (update vacant 0 (some a)) 2 (some b)) 3 (some c))) =
    ∑ b, ∑ c, ∑ a, p 0 a * p 2 b * p 3 c * B (update (update (update vacant 0 (some a)) 2 (some b)) 3 (some c)) by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hq, hq, hq, ← h, ren3]
  change p 2 b * p 3 c * p 0 a * _ = _
  ring
theorem ex013 (h : Sw.Re ex φ A B) (hq : ∀ i a, q i (φ a) = p (ex i) a) : blk q A {0,1,3} = blk p B {1,2,3} := by
  rw [blk_three _ (by decide) (by decide), blk_three _ (by decide) (by decide), re3 φ]
  rw [show (∑ a, ∑ b, ∑ c, p 1 a * p 2 b * p 3 c * B (update (update (update vacant 1 (some a)) 2 (some b)) 3 (some c))) =
    ∑ b, ∑ c, ∑ a, p 1 a * p 2 b * p 3 c * B (update (update (update vacant 1 (some a)) 2 (some b)) 3 (some c)) by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hq, hq, hq, ← h, ren3']
  change p 2 b * p 3 c * p 1 a * _ = _
  ring
end jets

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool} {d J : ℕ} [NeZero d] [NeZero J]
  {c : Cst} {R₀ : ℝ} {N : ℕ} {E : Type} [Fintype E] {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ}

/-- the flip of the two density times -/
def flip (X F : Type) : Coord Bool X F ≃ Coord Bool X F :=
  (Equiv.prodCongr (⟨not, not, Bool.not_not, Bool.not_not⟩ : Bool ≃ Bool) (Equiv.refl X)).sumCongr (Equiv.refl F)

theorem u4_flip (m : ℕ) (s s' : Bool) (k l : ℕ) (t : Bool) : u4 J m s' s l k (!t) = u4 J m s s' k l t := by
  cases t <;> rfl

theorem swap_all (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) (s s' : Bool) (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) :
    I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 9 γ = I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s' s e' e l k 8 γ ∧
    I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 7 γ = I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s' s e' e l k 6 γ := by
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
  constructor
  · change blk p _ {1,2,3} * (∑ i, V84Z.sl (p 0) (V84Z.slope d J ρ' γ i) + blk p _ {0}) =
      blk q _ {0,1,3} * (∑ i, V84Z.sl (q 2) (V84Z.slope d J ρ' γ i) + blk q _ {2})
    rw [ex013 h hq, ex1 h hq 2]
    congr 2
  · change blk p _ {0,2,3} * (rd (p 1) (dens d J r γ) + blk p _ {1} + -(o e:ℂ)) =
      blk q _ {0,1,2} * (rd (q 3) (dens d J r' γ) + blk q _ {3} + -(o e:ℂ))
    rw [ex012 h hq, ex1 h hq 3, rd' 3]
    rfl

theorem T4_ex (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) {n n' : Fin 11}
    (h : ∀ s s' e e' k l γ, I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l n γ = I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s' s e' e l k n' γ) :
    T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n = T4 b ε P hor (J := J) c R₀ ρ τ N f o a m n' := by
  unfold T4 avB
  congr 2
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [h]

/-- **T4 m 9 = T4 m 8** -/
theorem T4_98 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) :
    T4 b ε P hor (J := J) c R₀ ρ τ N f o a m 9 = T4 b ε P hor (J := J) c R₀ ρ τ N f o a m 8 :=
  T4_ex f o a m fun s s' e e' k l γ => (swap_all f o a m s s' e e' k l γ).1
/-- **T4 m 7 = T4 m 6** -/
theorem T4_76 (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (a : Link d → E) (m : ℕ) :
    T4 b ε P hor (J := J) c R₀ ρ τ N f o a m 7 = T4 b ε P hor (J := J) c R₀ ρ τ N f o a m 6 :=
  T4_ex f o a m fun s s' e e' k l γ => (swap_all f o a m s s' e e' k l γ).2

section items
variable [Countable (FH.C86Q.Lab' b ε P hor d J c R₀ N)] {q : FH.C86Q.Couplings b ε hor d} {h₂ : 2 ≤ d}
  {B : J86.Book d J (FH.C86Q.Lab' b ε P hor d J c R₀ N)} {f : Link d → HI.Site d → ℝ} {o : Link d → ℝ} {cs : J86D.Join.Costs} {a : Link d → E}
theorem avv_98 (h : V84K.ItemAVV q h₂ B f o cs a ρ τ 8) : V84K.ItemAVV q h₂ B f o cs a ρ τ 9 := fun γ hγ =>
  (h γ hγ).mono fun m hm dv => by rw [T4_98]; exact hm dv
theorem item_76 (h : V84K.Item6 q h₂ B f o cs a ρ τ) : V84K.Item7 q h₂ B f o cs a ρ τ := fun γ hγ =>
  (h γ hγ).mono fun m hm dv => by
    obtain ⟨x,⟨K,h1,h2⟩,h3⟩ := hm dv
    refine ⟨x,⟨fun α ω i j y => K α ω j i y, fun α i hi j hj y hy => h1 α j hj i hi y hy, h2⟩, ?_⟩
    rw [T4_76]; exact h3
end items
end FH.I6
#print axioms FH.I6.avv_98
#print axioms FH.I6.item_76

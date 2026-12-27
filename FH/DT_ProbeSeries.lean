/-
Selecting the earliest available time and discarding the next 1024 possible indices gives separated aligned windows. The discount is stated in terms of all the requested indices.
-/
import FH.DT_ProbeStep
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K


namespace Inspect
open Classical FH.F4 FH.BR Transfer Temporal Mirror
variable {m : ℕ} {Q B : Box} {P : Params} {Φ : FHG.MPot} {z : State}
variable {τ cμ cp C d e ε α t s x y : ℝ} {j : ℤ} {π : List Timed} {A B₁ : Finset ℝ}
variable {u : ℕ → ℝ} {K : Finset ℕ} {i j' : ℕ}


def Spaced (u : ℕ → ℝ) := ∀ i j : ℕ, i ≤ j → u i + j ≤ u j + i
def Room (Q : Box) (s : ℝ) := Q.t0+512 < s ∧ s+512 < Q.t1

theorem next (h : K.Nonempty) : ∃ i ∈ K, ∃ T : Finset ℕ, T ⊂ K ∧
    ((K.card:ℝ) ≤ (T.card:ℝ)+1025) ∧ ∀ j ∈ T, i+1025 ≤ j := by
  let i := K.min' h
  let T := K.filter (fun j => i+1025 ≤ j)
  have a : i ∈ K := Finset.min'_mem _ _
  have c : K ⊆ T ∪ Finset.Ico i (i+1025) := by
    intro j hj
    by_cases p : i+1025 ≤ j
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hj,p⟩)
    exact Finset.mem_union_right _ (Finset.mem_Ico.2 ⟨Finset.min'_le _ _ hj,lt_of_not_ge p⟩)
  have t := (Finset.card_le_card c).trans (Finset.card_union_le _ _)
  rw [Nat.card_Ico,Nat.add_sub_cancel_left] at t
  exact ⟨i,a,T,⟨Finset.filter_subset _ _,fun k => by simpa [T] using k a⟩,
    by exact_mod_cast t,fun j hj => (Finset.mem_filter.1 hj).2⟩

theorem Monitor.series (f : Monitor P Φ m d τ cμ cp C α) (r : Plate m d Q)
    (p : Wall Q π) (h : Spaced u) (k : ∀ i ∈ K, clean τ π (u i))
    (g : ∀ i ∈ K, Room Q (u i)) :
    ticket P Φ α Q π (K.image u) (cap d P.ε₀ - net τ*d^2*K.card) := by
  induction K using Finset.strongInductionOn generalizing Q π with
  | _ K ih =>
    rcases K.eq_empty_or_nonempty with hK|hK
    · subst K
      simpa using f.whole r p
    obtain ⟨i,hi,T,hT,n,b⟩ := next hK
    obtain ⟨x,y,mx,my,a1,a2,a3,a4,a5⟩ := interval (u i)
    obtain ⟨s1,s2⟩ := g i hi
    have hx : Interior Q x := ⟨by linarith,by linarith⟩
    have hy : Interior (last Q hx) y :=
      ⟨by change x < y; linarith,by rw [last_end]; linarith⟩
    have sep (j : ℕ) (hj : j ∈ T) : y+512 < u j := by
      have c := b j hj
      have q : (i:ℝ)+1025 ≤ j := by exact_mod_cast c
      linarith [h i j (by omega)]
    have s : ∀ w ∈ T.image u, y ≤ w := by
      intro w hw
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.1 hw
      linarith [sep j hj]
    have t := ih T hT (upper (upper r hx mx) hy my) ((p.right hx).right hy)
      (fun j hj q hq => k j (hT.1 hj) q (List.mem_filter.1 (List.mem_filter.1 hq).1).1)
      (fun j hj => ⟨sep j hj,by rw [last_end,last_end]; exact (g j (hT.1 hj)).2⟩)
    have l := f.step r p (k i hi) hx hy mx my a5 a2 a3 s n t
    exact weaken l (Finset.union_subset (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hi))
      (Finset.image_mono u hT.1)) le_rfl

end Inspect
end FH.DT
#print axioms FH.DT.Inspect.Monitor.series


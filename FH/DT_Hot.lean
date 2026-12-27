/-
The exact crowding observable is dominated by the generating function over all sets of selected classes containing the seam.
-/
import FH.DT_SelJ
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

variable {m : ℕ} {P₀ : Params} {c : DConst} {S : State} {Φ : MPot} {C Cp : ℝ}
  {rk : RankRule} {X : Fixd} {lam : Record}

variable {I : Finset (Site × ℕ)} {w : Word} {P : Params} {Φp : State → ℕ → MPot}

def fee (P : Params) (m k : ℕ) : ℝ :=
  if threshold P m < (k:ℝ) then (k:ℝ) * Real.log k else 0

def total (P : Params) (m : ℕ) (h : THist) : ℝ :=
  ∑ x ∈ (cubeBox (m / b₀)).sites, ∑ j ∈ Finset.range m, fee P m (cellMoves h x j)

theorem total_eq (P : Params) (m : ℕ) (h : THist) : crowdX P m h = er (total P m h) := rfl

theorem total_nn (P : Params) (m : ℕ) (h : THist) : 0 ≤ total P m h := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => ?_
  unfold fee
  split_ifs
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  · exact le_rfl

def prize (P : Params) (m : ℕ) (z : CellT) (k : ℕ) : ℝ≥0∞ :=
  if seam m z ∨ threshold P m < (k:ℝ) then er (Real.exp (fee P m k / 4)) else 0

def family (m : ℕ) : Finset (Finset CellT) := (cells m).powerset.filter (covers m)


theorem occ_eq (w : Word) (u : ∀ i, Mv m (ev i)) (z : CellT) :
    nocc m z (ms ts ev) = cellMoves (tH w ts ev) z.1 z.2 := by
  rw [nocc,ms_list,Multiset.filter_coe]
  change ((lst ts ev).filter _).length = _
  rw [cellMoves]
  change _ = ((lst ts ev).filter _).length
  refine congrArg List.length (List.filter_congr ?_)
  have p : ∀ y ∈ lst ts ev, Mv m y.2 := lst_forall.2 u
  intro y hy
  simp only [cls,p y hy,true_and]

theorem total_sum (P : Params) (hd : b₀ ∣ m) (hm : 0 < m)
    (w : Word) (u : ∀ i, Mv m (ev i)) :
    total P m (tH w ts ev) = ∑ z ∈ cells m, fee P m (nocc m z (ms ts ev)) := by
  rw [total,cells,Finset.sum_product,cube_sites hd hm]
  simp only [occ_eq w u]
  rfl

theorem generating (P : Params) (m : ℕ) (M : Multiset Ev) :
    er (Real.exp ((∑ z ∈ cells m, fee P m (nocc m z M))/4)) ≤
      ∑ I ∈ family m, pack m I (prize P m) M := by
  let q := fun z => seam m z ∨ threshold P m < (nocc m z M:ℝ)
  let I := (cells m).filter q
  have hi : I ∈ family m := Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _),
      fun z hz hs => Finset.mem_filter.2 ⟨hz,Or.inl hs⟩⟩
  refine le_trans (b := pack m I (prize P m) M) (le_of_eq ?_)
    (Finset.single_le_sum (f := fun I => pack m I (prize P m) M) (fun _ _ => zero_le _) hi)
  have e : ∑ z ∈ I, fee P m (nocc m z M) = ∑ z ∈ cells m, fee P m (nocc m z M) :=
    Finset.sum_filter_of_ne fun z _ h => Or.inr (by
      by_contra k; exact h (if_neg k))
  rw [← e,Finset.sum_div,Real.exp_sum,ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  refine Finset.prod_congr rfl fun z hz => ?_
  exact (if_pos (Finset.mem_filter.1 hz).2).symm

theorem J_sum {α : Type} (s : Finset α) {G : α → Multiset Ev → ℝ≥0∞}
    (h : ∀ a, MM (G a)) {a b : ℝ} :
    J a b (fun M => ∑ x ∈ s, G x M) = ∑ x ∈ s, J a b (G x) := by
  have u (M) : ∑ x ∈ s, G x M = ∑' x : s, G x M := by
    rw [tsum_fintype,← Finset.sum_attach]
    rfl
  simp only [u]
  rw [J_tsum (fun x : s => h x),tsum_fintype,← Finset.sum_attach s]
  rfl

theorem family_sum (m : ℕ) (F : CellT → ℝ≥0∞) :
    ∑ I ∈ family m, ∏ z ∈ I, F z ≤ ∏ z ∈ cells m, (F z + 1) := by
  rw [Finset.prod_add F (fun _ => 1)]
  simp only [Finset.prod_const_one,mul_one]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

end Charge
end FH.DT
#print axioms FH.DT.Charge.generating
#print axioms FH.DT.Charge.total_sum
#print axioms FH.DT.Charge.J_sum

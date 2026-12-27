/-
FH.GX8_Clock. Select every ordinary move with nonzero cap penalty. For a zero penalty there is no need to pay a selection charge.
-/
import FH.GX8_Caps
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.GX8
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

def clock (A : Set ℝ) (T : ℝ) (fl : FreeList) :=
  ((moveTimes fl).map (near A T)).sum

theorem keep (f : ℝ → ℝ) (l : List Ev) :
    ∃ K : List Ev, K.Sublist l ∧ (∀ x ∈ K, f x.1 ≠ 0) ∧
      ((l.map Prod.fst).map f).sum = ((K.map Prod.fst).map f).sum := by
  induction l with
  | nil => exact ⟨[],List.Sublist.refl _,by simp,rfl⟩
  | cons y l ih =>
    obtain ⟨K,a,b,c⟩ := ih
    by_cases e : f y.1 = 0
    · exact ⟨K,a.cons y,b,by simp only [List.map_cons,List.sum_cons,e,c,zero_add]⟩
    refine ⟨y::K,a.cons₂ _,?_,by simp only [List.map_cons,List.sum_cons,c]⟩
    simpa only [List.forall_mem_cons] using And.intro e b


theorem clk_cost {A : Set ℝ} (p : 0 ≤ T) (a : A ⊆ {t | t ∈ slots Q})
    (h : ∀ i, near A T (ts i) ≠ 0) :
    (∑ i, near A T (ts i)) + (n:ℝ)*T/2 ≤ sumPeak 1 Q.t0 (slots Q) ts := by
  have en : (n:ℝ)*T/2 = ∑ _i : Fin n, T/2 := by simp [mul_div_assoc]
  rw [en,← Finset.sum_add_distrib,sumPeak]
  exact Finset.sum_le_sum fun i _ =>
    (add_le_add (le_refl (near A T (ts i))) (half_le_self p)).trans
      (dist_fee a (ts i) (prev Q.t0 ts i) (h i))

theorem clk_list {A : Set ℝ} (p : 0 ≤ T) (a : A ⊆ {t | t ∈ slots Q})
    (h : ∀ x ∈ lst ts ev, near A T x.1 ≠ 0) :
    E ((((lst ts ev).map Prod.fst).map (near A T)).sum/2) ≤ invoice Q T n ts ev := by
  have r : ∀ i, near A T (ts i) ≠ 0 :=
    fun i => h (ts i,ev i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  rw [lst,List.map_ofFn,List.map_ofFn,List.sum_ofFn]
  exact check Q ev (clk_cost p a r)
theorem chosen {A : Set ℝ} (p : 0 ≤ T) (a : A ⊆ {t | t ∈ slots Q}) :
    Ins.Selects Q (fun fl => E (clock A T fl/2)) (invoice Q T) := by
  apply uses
  intro n ts ev hs
  obtain ⟨K,k,h,v⟩ := keep (near A T) (moves (lst ts ev))
  obtain ⟨m,t,e,u,b⟩ := srt_get K ((sorted hs).sublist k)
  rw [b] at k h v
  refine ⟨m,t,e,u,k,?_⟩
  rw [clock,times,v]
  exact clk_list p a h
#print axioms chosen
end FH.GX8

/-
  Distribute flags to their unique deep child, with exact accounting for lost premiums.
-/
import FH.SH_PDeep
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {r₀ s u R : ℝ} {Fl : List Flag} {F : Flag}

open Classical in
def saved (P : Params) (u : ℝ) (B : ι → Box) (Fl : List Flag) (i : ι) :=
  Fl.filter fun F => keep P u (B i) F

open Classical in
def lost (P : Params) (u : ℝ) (I : Finset ι) (B : ι → Box) (Fl : List Flag) :=
  Fl.filter fun F => ¬ ∃ i ∈ I, keep P u (B i) F

theorem saved_ok (hf : FlagsOk P r₀ s Q Fl) (hs : u ≤ s) (hp : 0 < u) (hδ : 0 ≤ P.δ)
    (B : ι → Box) (i : ι) : FlagsOk P r₀ u (B i) (saved P u B Fl i) := by
  classical
  have mem : ∀ F ∈ saved P u B Fl i, F ∈ Fl ∧ keep P u (B i) F := fun _ h =>
    ⟨(List.mem_filter.1 h).1,of_decide_eq_true (List.mem_filter.1 h).2⟩
  exact ⟨fun F h => ⟨(hf.scale F (mem F h).1).1,(mem F h).2.1⟩,
    fun F h => (mem F h).2.2,hf.disj.sublist List.filter_sublist,
    fun F h => ⟨(hf.coef F (mem F h).1).1,
      (hf.coef F (mem F h).1).2.trans
        (add_le_add_left (Real.rpow_le_rpow_of_nonpos hp hs (neg_nonpos.mpr hδ)) _)⟩,
    fun F h => hf.law F (mem F h).1⟩

theorem lost_ok (hf : FlagsOk P r₀ s Q Fl) (I : Finset ι) (B : ι → Box) (u : ℝ) :
    FlagsOk P r₀ s Q (lost P u I B Fl) :=
  ⟨fun F h => hf.scale F (List.mem_of_mem_filter h),fun F h => hf.inside F (List.mem_of_mem_filter h),
    hf.disj.sublist List.filter_sublist,fun F h => hf.coef F (List.mem_of_mem_filter h),
    fun F h => hf.law F (List.mem_of_mem_filter h)⟩

open Classical in
theorem saved_mul (P : Params) (u : ℝ) (B : ι → Box)
    (F : Flag) (Fl : List Flag) (i : ι) (p : Flag → ℝ≥0∞) :
    ((saved P u B (F::Fl) i).map p).prod =
    (if keep P u (B i) F then p F else 1) * ((saved P u B Fl i).map p).prod := by
  by_cases h : keep P u (B i) F <;> simp [saved,h]

open Classical in
theorem saved_add (P : Params) (u : ℝ) (B : ι → Box)
    (F : Flag) (Fl : List Flag) (i : ι) :
    premium (saved P u B (F::Fl) i) =
    (if keep P u (B i) F then F.rho * F.r ^ (3/2:ℝ) else 0) + premium (saved P u B Fl i) := by
  by_cases h : keep P u (B i) F <;> simp [saved,h,premium]

theorem retain (D : Dv I B Q S) (P : Params) (u : ℝ) (hr : ∀ F ∈ Fl, 256 ≤ F.r) :
    Retain I B Fl (saved P u B Fl) (premium (lost P u I B Fl)) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro i _ F h
    exact ⟨hr F (List.mem_of_mem_filter h),(of_decide_eq_true (List.mem_filter.1 h).2).2⟩
  · intro p hp
    induction Fl with
    | nil => simp [saved]
    | cons F Fl ih =>
      have h := ih (fun f h => hr f (List.mem_cons_of_mem _ h))
      have hrF : 1 ≤ F.r := by linarith [hr F List.mem_cons_self]
      simp only [List.map_cons,List.prod_cons,saved_mul,Finset.prod_mul_distrib]
      refine mul_le_mul' ?_ h
      by_cases hx : ∃ i ∈ I, keep P u (B i) F
      · obtain ⟨i,hi,hh⟩ := hx
        rw [Finset.prod_eq_single_of_mem i hi,if_pos hh]
        intro j hj hji
        exact if_neg fun h' => hji (keep_unique D hrF hj hi h' hh)
      · push_neg at hx
        rw [Finset.prod_eq_one fun i hi => if_neg (hx i hi)]
        exact hp F
  · induction Fl with
    | nil => simp [saved,premium,lost]
    | cons F Fl ih =>
      have h := ih (fun f h => hr f (List.mem_cons_of_mem _ h))
      have hrF : 1 ≤ F.r := by linarith [hr F List.mem_cons_self]
      simp only [saved_add,Finset.sum_add_distrib]
      have pr : premium (F::Fl) = F.rho * F.r ^ (3/2:ℝ) + premium Fl := rfl
      rw [pr]
      by_cases hx : ∃ i ∈ I, keep P u (B i) F
      · have lo : lost P u I B (F::Fl) = lost P u I B Fl := by simp [lost,hx]
        obtain ⟨i,hi,hh⟩ := hx
        rw [lo,Finset.sum_eq_single_of_mem i hi,if_pos hh]
        · linarith
        intro j hj hji
        exact if_neg fun h' => hji (keep_unique D hrF hj hi h' hh)
      · have lo : lost P u I B (F::Fl) = F::lost P u I B Fl :=
          List.filter_cons_of_pos (decide_eq_true hx)
        push_neg at hx
        rw [lo,Finset.sum_eq_zero fun i hi => if_neg (hx i hi)]
        have hl : premium (F::lost P u I B Fl) = F.rho * F.r ^ (3/2:ℝ) + premium (lost P u I B Fl) := rfl
        rw [hl]
        linarith

#print axioms saved_ok
#print axioms retain
end FH.QG.SH.MF

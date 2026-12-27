/-
Single exponential charge for the full alphabet of admissible crossing moves. A uniform bound per crossing is enough.
-/
import FH.DT_Wrapped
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

def Covered (m : ℕ) (S : Set ℝ) (I : Finset ι) (B : ι → Box) (A : Finset FreeEvent) : Prop :=
  ∀ (t : ℝ) e, 0 < t → t < m → t ∉ S → Mv m e → Cr I B t e → e ∈ A

def toll (P : Params) (β : ℝ) (A : Finset FreeEvent) (e : FreeEvent) : ℝ≥0∞ :=
  if e ∈ A then er (P.τ / 2 * Real.exp β) else 0

def rateA (P : Params) (β : ℝ) (A : Finset FreeEvent) : ℝ :=
  A.card * (P.τ / 2 * Real.exp β)

theorem rateA_nn (P : Params) (β : ℝ) (A : Finset FreeEvent) : 0 ≤ rateA P β A := by
  unfold rateA
  have := P.hτ
  positivity

theorem toll_sum (P : Params) (β : ℝ) (A : Finset FreeEvent) :
    ∑' e, toll P β A e = er (rateA P β A) := by
  unfold toll rateA
  rw [tsum_eq_sum (s:=A) (fun e he => if_neg he),
    Finset.sum_congr rfl (fun e he => if_pos he), Finset.sum_const,nsmul_eq_mul,
    ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]

theorem amp0 (P : Params) {y : Ev} (h : Mv m y.2) : ampL P 0 0 y = P.τ/2 := by
  obtain ⟨x,o,a,b,a',b',e,_⟩ := h
  rw [ampL,e]
  simp [amplitude,mvE]

theorem amp_prod0 (P : Params) (L : List Ev) : 0 ≤ (L.map (ampL P 0 0)).prod := by
  induction L with
  | nil => simp
  | cons y L ih =>
    rw [List.map_cons,List.prod_cons]
    exact mul_nonneg (ampL_nn le_rfl y) ih

theorem toll_prod (P : Params) (β : ℝ)
    (h : ∀ y ∈ L, Mv m y.2 ∧ y.2 ∈ A) :
    er (L.map (ampL P 0 0)).prod * er (Real.exp (β * L.length)) =
      (L.map fun y => toll P β A y.2).prod := by
  induction L with
  | nil => simp
  | cons y L ih =>
    obtain ⟨a,c⟩ := h y (by simp)
    specialize ih (fun z hz => h z (List.mem_cons_of_mem y hz))
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,← ih,amp0 P a,toll,if_pos c,
      List.length_cons,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
    have p : 0 ≤ P.τ / 2 := by have := P.hτ; positivity
    rw [ENNReal.ofReal_mul p,ENNReal.ofReal_mul p,ENNReal.ofReal_mul (Real.exp_pos _).le]
    ac_rfl

theorem toll_split (P : Params) (β : ℝ)
    (h : ∀ y ∈ L, Mv m y.2 ∧ 0 < y.1 ∧ y.1 < m ∧ y.2 ∈ A) :
    er ((wraps m L).map (ampL P 0 0)).prod * er ((cuts m L).map (ampL P 0 0)).prod *
      er (Real.exp (β * L.length)) = (L.map fun y => toll P β A y.2).prod := by
  have c := combine (m:=m) (L:=L) (fun y hy =>
    ⟨(h y hy).1.okT,(h y hy).2.1,(h y hy).2.2.1⟩)
  rw [← ENNReal.ofReal_mul (amp_prod0 P _), ← List.prod_append, ← List.map_append,
    (c.map (ampL P 0 0)).prod_eq]
  exact toll_prod P β (m:=m) (fun y hy => ⟨(h y hy).1,(h y hy).2.2.2⟩)

theorem cross_data (a : Covered m S I B A) (mv : ∀ i, Mv m (ev i))
    (ht : ∀ i, 0 < ts i ∧ ts i < m) (htS : ∀ i, ts i ∉ S)
    (hp : L.Perm ((lst ts ev).filter fun y => Cr I B y.1 y.2)) :
    ∀ y ∈ L, Mv m y.2 ∧ 0 < y.1 ∧ y.1 < m ∧ y.2 ∈ A := by
  intro y hy
  obtain ⟨hy',hc⟩ := List.mem_filter.1 (hp.mem_iff.1 hy)
  obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 hy'
  exact ⟨mv i,(ht i).1,(ht i).2,a _ _ (ht i).1 (ht i).2 (htS i) (mv i) (of_decide_eq_true hc)⟩

end Partition
end FH.DT
#print axioms FH.DT.Partition.toll_split
#print axioms FH.DT.Partition.toll_sum


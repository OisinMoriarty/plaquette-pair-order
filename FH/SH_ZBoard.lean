/-
  Admissible disjoint lists of rectangular probes, each carrying its own chosen scalar tilt.
-/
import FH.SH_ZEntropy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {β : Site → ℝ → Fin 3 → ℝ} {l : List Timed} {a : Word}
variable {I : Finset ι} {N : ℕ} {A C V R₀ L W U q ε τ : ℝ} {f g : FreeList → ℝ≥0∞}

structure Board (ι : Type) where
  I : Finset ι
  R : ι → Box
  V : ι → ℝ
  pos : ∀ i ∈ I, 0 < V i
  vol : ∀ i ∈ I, (R i).vol ≤ V i

namespace Board
variable (D : Board ι)

def valid (T : Finset ι) : Prop :=
  T ⊆ D.I ∧ (T:Set ι).PairwiseDisjoint (fun j => region (D.R j))

def all (N : ℕ) := D.I ×ˢ angles N

open Classical in
def lists (N : ℕ) := (D.all N).powerset.filter fun T : Finset (ι × ℤ) =>
  (T:Set (ι × ℤ)).PairwiseDisjoint (fun j => region (D.R j.1))

def probe (H : Observer) (i : Fin 3) (A C w ε : ℝ) (N : ℕ) (p : ι × ℤ) (fl : FreeList) :=
  let z := angle ε N p.2
  z * H.J i (D.R p.1) fl - (A * z^2 * (D.R p.1).vol + C * wide (D.R p.1) w^2)

def value (H : Observer) (i : Fin 3) (C w ε q : ℝ) (N : ℕ) (j : ι) (fl : FreeList) :=
  ε/2 * gain (D.V j) (H.J i (D.R j) fl) - D.V j/(N:ℝ)^2 - C * wide (D.R j) w^2 - q

theorem trial {H : Observer} {μ : Mean} {i : Fin 3} (h : H.Tests μ i A C L w) (e : Strong A ε)
    (hn : 0 < N) (T : Finset (ι × ℤ)) (ht : T ∈ D.lists N) :
    μ.E (fun fl => er (Real.exp (∑ p ∈ T, D.probe H i A C w ε N p fl))) ≤ er (Real.exp L) := by
  classical
  obtain ⟨ht₁,ht₂⟩ := Finset.mem_filter.1 ht
  have ht₃ := Finset.mem_powerset.1 ht₁
  have hh := h _ T (fun p => D.R p.1) (fun p => angle ε N p.2) ht₂
    fun p hp => (angle_le e.pos.le hn (Finset.mem_product.1 (ht₃ hp)).2).trans e.small
  simp only [probe,Finset.sum_sub_distrib]
  simp only [sub_eq_neg_add,Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [μ.smul]
  refine (mul_le_mul_left' hh _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add]
  congr 2
  ring

theorem choose {H : Observer} {i : Fin 3} (e : Strong A ε) (hn : 0 < N) (q C w : ℝ)
    (fl : FreeList) {S : Finset ι} (hs : D.valid S) :
    ∃ T ∈ D.lists N, ∑ j ∈ S, D.value H i C w ε q N j fl ≤
      ∑ p ∈ T, (D.probe H i A C w ε N p fl - q) := by
  classical
  have sel (j : ι) (hj : j ∈ S) := e.gain hn (D.pos j (hs.1 hj)) (D.vol j (hs.1 hj)) (H.J i (D.R j) fl)
  choose! k hk hopt using sel
  let f := fun j => (j,k j)
  have hf : Function.Injective f := fun _ _ h => (Prod.mk.inj h).1
  refine ⟨S.image f, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩,?_⟩
  · intro p hp
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.2 ⟨hs.1 hj,hk j hj⟩
  · intro a ha b hb hab
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hb
    exact hs.2 hj hl (fun eq => hab (congrArg f eq))
  · rw [Finset.sum_image hf.injOn]
    refine Finset.sum_le_sum fun j hj => ?_
    simp only [f,probe,value]
    linarith only [hopt j hj]

end Board

#print axioms Board.trial
#print axioms Board.choose
end FH.QG.SH.MF

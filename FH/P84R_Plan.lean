/-
The common offset avoids all prescribed times on every period copy.
At Rules10 parameters the shift, separation and the minimum retained
radius follow from the previously chosen threshold.
-/
import FH.P84R_Prepare
import FH.P84R_Pick
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Model prm Pref)
variable {M : Model} {F : Fix3} {q : Par} {μ m c Cp : ℝ}
    {b L J : ℕ} {V : Network L J → Prop}

def Safe (G : FHG.Graph) (δ : ℝ) : Prop :=
  ∀ i (j : ℤ), (G.node i).time ≠ (j:ℝ)+δ

theorem avoid (s : Set ℝ) (a : s.Countable) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ i : ℤ, (i:ℝ)+δ ∉ s := by
  let T := (fun z : ℝ × ℤ => z.1-z.2) '' (s ×ˢ Set.univ)
  have h : T.Countable := (a.prod (Set.countable_univ : (Set.univ : Set ℤ).Countable)).image _
  by_contra! f
  have w : Set.Ioo (0:ℝ) 1 ⊆ T := by
    intro y hy
    obtain ⟨i,l⟩ := f y hy.1 hy.2
    exact ⟨(i+y,i),⟨l,Set.mem_univ _⟩,by dsimp;ring⟩
  have t := measure_mono_null w (h.measure_zero (μ:=volume))
  simp at t

theorem safe (G A : FHG.Graph) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ Safe G δ ∧ Safe A δ := by
  obtain ⟨δ,d,e,g⟩ := avoid _ ((Set.countable_range fun i => (G.node i).time).union
    (Set.countable_range fun i => (A.node i).time))
  exact ⟨δ,d,e,fun i j h => g j (.inl ⟨i,h⟩),fun i j h => g j (.inr ⟨i,h⟩)⟩

theorem Prepared.selection (h : Prepared M F q μ m c Cp b L J)
    (j : 2*L ∣ J) (y : 0 < J)
    (a : State (concrete M F q μ m b L J V)) (n : 1 ≤ a.f) :
    Nonempty (Pick (prm M F q μ m) L J (FHGR.ellOf b L) (radius b L F.X.P₀.K) a.R) := by
  have g := h.room.grid h.localF.ok j y
  have r : (F.X.P₀.B:ℝ) ≤ 3/2*q.Df := (h.scales V).base
  have f := r.trans (max_le_iff.mp h.room.room).1
  refine pick g a.sep ?_ n
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left f (Nat.cast_nonneg _)).trans (h.room.bounds h.localF.ok).1

theorem Prepared.pattern (h : Prepared M F q μ m c Cp b L J)
    (j : 2*L ∣ J) (y : 0 < J)
    (a : State (concrete M F q μ m b L J V)) (n : 1 ≤ a.f) :
    ∃ (p : Pick (prm M F q μ m) L J (FHGR.ellOf b L) (radius b L F.X.P₀.K) a.R) (δ : ℝ),
      0 < δ ∧ δ < 1 ∧ Safe a.net.G δ ∧ Safe a.net.A δ ∧
      p.indices ⊆ p.marks δ ∧ (p.marks δ).card ≤ 3*a.f ∧
      a.f ≤ (8*F.X.P₀.K)^3*p.indices.card := by
  obtain ⟨p⟩ := h.selection j y a n
  obtain ⟨δ,d,e,l,r⟩ := safe a.net.G a.net.A
  exact ⟨p,δ,d,e,l,r,p.kept d e,p.few_marks δ,p.many_indices⟩

#print axioms avoid
#print axioms safe
#print axioms Prepared.selection
#print axioms Prepared.pattern
end FH.P84R

/-
  Coordinate readings for a fixed parent and the normalized rectangular test bound needed by the trace estimate.
-/
import FH.SH_ZScalar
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

structure Observer where
  P : Params
  Q : Box
  G : Graph
  lam : Record

namespace Observer
variable (H : Observer)

def hist (fl : FreeList) : MHist := ⟨H.Q,H.lam,H.G,fl,false⟩

def J (i : Fin 3) (Q : Box) (fl : FreeList) := reading H.P (H.hist fl) Q (axis i)

theorem intJ (i : Fin 3) (Q : Box) : RealFM (H.J i Q) := by
  have hu : UnitField (step Q (axis i)) := by
    refine ⟨fun x s => ?_,step_meas _ _⟩
    unfold step
    split
    · exact (unit_axis _).le
    · simp [n3]
  intro n ev
  unfold J reading current
  simp only [hist,lst,List.map_ofFn,List.sum_ofFn,Function.comp_apply]
  refine (measurable_const.add ?_).add ?_
  · refine Finset.measurable_sum _ fun j _ => ?_
    exact (hu.meas_mv (ev j)).comp (measurable_pi_apply j)
  · simp only [logbook,MHist.pres,Bool.false_eq_true,if_false,FH.K.allActs_eq]
    exact (FH.K.sort_dm (T:=fun ts : Fin n → ℝ => ts) measurable_id
      (FH.K.symA (presG H.Q H.lam H.G) ev)).meas
        (G:=fun l ts => vertical H.P (step Q (axis i)) H.Q H.lam.wlo (l.map (FH.K.evT ts)))
          fun l => hu.symbolic H.P H.Q H.lam.wlo l

def Tests (μ : Mean) (i : Fin 3) (A C L w : ℝ) : Prop :=
  ∀ (ι : Type) (I : Finset ι) (R : ι → Box) (z : ι → ℝ),
    (I : Set ι).PairwiseDisjoint (fun j => region (R j)) → (∀ j ∈ I, |z j| ≤ 1/2) →
    μ.E (fun fl => er (Real.exp (∑ j ∈ I, z j * H.J i (R j) fl))) ≤
      er (Real.exp (L + ∑ j ∈ I, (A * z j ^ 2 * (R j).vol + C * wide (R j) w ^ 2)))

def Prices (μ : Mean) (A C L w : ℝ) : Prop :=
  ∃ b : Vec, n3 b ≤ 1/2 ∧ ∀ (ι : Type) (t : Boxes ι), t.b = b →
    μ.E (fun fl => er (Real.exp (t.reads H.P (H.hist fl)))) ≤
      er (Real.exp (L + A * t.bulk + C * t.area w))

theorem Prices.tests {H : Observer} {μ : Mean} (p : H.Prices μ A C L w) (i : Fin 3) :
    H.Tests μ i A C L w := by
  obtain ⟨b,hb,h⟩ := p
  intro ι I R z hr hz
  have hh (j : ι) (hj : j ∈ I) : n3 (b + z j • axis i) ≤ 1 := by
    have t := Boxes.n3_square b (z j • axis i)
    rw [axis_norm] at t
    have h₁ := sq_le_sq₀ (show 0 ≤ n3 b from Real.sqrt_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2) |>.mpr hb
    have h₂ := sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2) |>.mpr (hz j hj)
    nlinarith
  let t : Boxes ι := ⟨I,R,fun j => z j • axis i,b,hr,by linarith,hh⟩
  have h' := h ι t rfl
  simp only [Boxes.reads,t,reading_smul,Boxes.bulk,Boxes.area,axis_norm,sq_abs] at h'
  simp only [J,Finset.sum_add_distrib,←Finset.mul_sum,mul_assoc,add_assoc] at h' ⊢
  exact h'

end Observer

#print axioms Observer.intJ
#print axioms Observer.Prices.tests
end FH.QG.SH.MF

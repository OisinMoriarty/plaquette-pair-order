/- Simultaneously enforce all real tests from one finite alphabet. -/
import FH.V22_Risk
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}
variable {Z : Finset Vec} {a : Ix → Vec} {i : Ix} 
open FH.QG.SH.Gauge
variable {H H' : ℝ≥0∞} {g g' : ℝ} {ph : Phase} {v x₃ : V3} {R : Box}

open FH.QG.SH.MF.Tr
variable {y N : ℝ} {u₀ : FluxSys} {ι : Type} {I : Finset ι} {μ : Mean}

theorem obey (h : Sample rk c w) (l : Floor rk Y c w (B+ε/4))
    {I : Finset (Ix → Vec)} (e : ∀ a, Valid Z j a → ∃ a' ∈ I, ∀ i ∈ cells (last j), a i = a' i)
    (u : ∀ a ∈ I, Pressure rk Y c w q j a (ε/4)) :
    Risk h.mean (Answers Y c w q Z j (B+ε)) (I.card * Real.exp (-(ε/2)*c.T)) := by
  let f (a : Ix → Vec) (fl : FreeList) := Real.exp (probe Y c w q j a (B+ε) fl)
  let g := Real.exp (-(ε/2)*c.T)
  have h₁ (a) (ha : a ∈ I) : Paid h.mean (f a) g := by
    refine Paid.of_meas (fun n ev => (probe_meas Y c w q j a (B+ε) n ev).exp)
      (Real.exp_pos _).le (expected h (u a ha) l)
  refine (Paid.sum I h₁).mono ?_ (by simp only [Finset.sum_const,nsmul_eq_mul,g,le_refl])
  intro fl _
  split
  · exact Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  · rename_i d
    unfold Answers at d
    obtain ⟨a,ha⟩ := not_forall.mp d
    obtain ⟨v,p⟩ := Classical.not_imp.mp ha
    obtain ⟨t,hi,ht⟩ := e a v
    refine (le_trans ?_ (Finset.single_le_sum (f:=fun i => f i fl) (fun _ _ => (Real.exp_pos _).le) hi))
    change 1 ≤ Real.exp (probe Y c w q j t (B+ε) fl)
    rw [←same_probe ht]
    exact Real.one_le_exp (sub_nonneg.mpr (le_of_not_ge p))

#print axioms obey
end FH.V22

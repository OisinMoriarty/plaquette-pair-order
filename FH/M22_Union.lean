/- Finite unions of exponentially unlikely failures under a witness mean. -/
import FH.V22_Selected
import FH.SH_KSeason
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T V K W t u s d r i j e z α β γ σ κ δ ε : ℝ}
   {m n k : ℕ} {S : Finset Pos} {f : ι → Box}

theorem failure {v : FreeList → ℝ} (h : RealFM v)
    (p : μ.E (fun fl => er (Real.exp (v fl))) ≤ er (Real.exp A)) :
    Risk μ (fun fl => v fl ≤ B) (Real.exp (A-B)) := by
  have t := mul_le_mul_left' p (er (Real.exp (-B)))
  rw [←μ.smul,expo,show -B + A = A-B by ring] at t
  refine (Paid.of_meas (f:=fun fl => Real.exp (-B)*Real.exp (v fl))
    (fun n ev => measurable_const.mul (h n ev).exp) (Real.exp_pos (A-B)).le ?_).shrink ?_
  · simpa only [ENNReal.ofReal_mul (Real.exp_pos _).le] using t
  intro fl _
  split
  · positivity
  rw [←Real.exp_add]
  exact Real.one_le_exp (by linarith)

theorem union {P : ι → FreeList → Prop} (h : ∀ i ∈ I, Risk μ (P i) ε) :
    Risk μ (fun fl => ∀ i ∈ I, P i fl) (I.card * ε) := by
  let cost (i) (fl) : ℝ := if P i fl then 0 else 1
  have k (i) (hi : i ∈ I) : Paid μ (cost i) ε := h i hi
  have b (i) (fl) : 0 ≤ cost i fl := by unfold cost;split <;> norm_num
  refine (Paid.sum I k).mono ?_ (by simp)
  intro fl _
  split
  · exact Finset.sum_nonneg fun i _ => b _ _
  · rename_i v
    obtain ⟨i,x⟩ := not_forall.mp v
    obtain ⟨t,a⟩ := Classical.not_imp.mp x
    have e := Finset.single_le_sum (f:=fun j => cost j fl) (fun _ _ => b _ _) t
    exact le_trans (by simp [cost,a]) e

#print axioms failure
#print axioms union
end FH.M22

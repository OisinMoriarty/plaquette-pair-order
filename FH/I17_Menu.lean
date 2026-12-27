/- Sum the positive volume rewards by ranging over all subsets of a fixed disjoint family. -/
import FH.I17_Bonus
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ K : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
open FH.T
variable {Y : Fixd} {β γ L α Df0 CA q R₀ θ Z : ℝ} {W : Wit}
    {md : Mode} {ℓ : ℝ≥0∞} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.QG.SH.Gauge
variable {r u C L₁ L₂ : ℝ}
open FH.QG.SH.MF.Tr
variable {p M : ℝ} {fl : FreeList} {t : Boxes ι} {μ : Mean}

theorem menu (Y : Fixd) (I : Finset ι) (B : ι → Box) (fl : FreeList) :
    ∃ S ∈ I.powerset, collect Y I B fl = ∑ i ∈ S, earn Y (B i) fl := by
  let S := I.filter fun i => 0 ≤ earn Y (B i) fl
  refine ⟨S,Finset.mem_powerset.mpr (Finset.filter_subset ..),?_⟩
  unfold collect S
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by unfold bonus;rw [max_def]

theorem card_budget (I : Finset ι) :
    ∑ _ ∈ I.powerset, Real.exp (-(I.card:ℝ)) ≤ 1 := by
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powerset,Real.exp_neg,←div_eq_mul_inv,
    div_le_one (Real.exp_pos _)]
  push_cast
  rw [← mul_one (I.card:ℝ),Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp 1]) _

theorem subtract {f : FreeList → ℝ} (h : μ.E (fun fl => BP.E (f fl)) ≤ BP.E L)
    (p : ℝ) : μ.E (fun fl => BP.E (f fl-p)) ≤ BP.E (L-p) := by
  simp only [sub_eq_neg_add,BP.E_add]
  unfold BP.E
  rw [μ.smul]
  exact mul_le_mul_left' h _

theorem collect_paid (hL : 0 ≤ L)
    (h : ∀ S ∈ I.powerset, μ.E (fun fl => BP.E (∑ i ∈ S, earn Y (B i) fl)) ≤ BP.E L) :
    Paid μ (collect Y I B) (L + I.card + 1) := by
  let u : Finset ι → FreeList → ℝ :=
    fun S fl => (∑ i ∈ S, earn Y (B i) fl) - (L + I.card)
  have hu (S : Finset ι) : RealFM (u S) := fun _ _ =>
    (Finset.measurable_fun_sum S (fun i _ => earn_meas Y (B i) _ _)).sub measurable_const
  have hm (S : Finset ι) (hS : S ∈ I.powerset) :
      μ.E (fun fl => BP.E (u S fl)) ≤ BP.E (-(I.card:ℝ)) := by
    exact (subtract (h S hS) (L + I.card)).trans_eq (by congr 1;ring)
  refine Paid.of_meas (collect_meas Y I B) (by positivity)
    ((μ.union I.powerset u (fun _ => -(I.card:ℝ)) (fun S _ => hu S) hm
      (collect Y I B) ?_ (show 0 ≤ L + (I.card:ℝ) by positivity)).trans
      (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (card_budget I))))
  intro fl _
  obtain ⟨S,hS,eq⟩ := menu Y I B fl
  exact ⟨S,hS,by rw [eq];unfold u;linarith⟩

#print axioms collect_paid
end FH.I17

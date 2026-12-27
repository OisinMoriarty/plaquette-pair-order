/- Average the second time parameter without assuming a measurable
   choice of a majorant. Both integrations use the actual Gibbs law. -/
import FH.J24_Valid
import FH.J16_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J24
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {ι : Type} {Φ : MPot} {X : ℝ≥0∞}
  {g : ℝ → ι → ℝ → List Ev → ℝ≥0∞}


def Pair (g : ℝ → ι → ℝ → List Ev → ℝ≥0∞) : Prop :=
  ∀ i n (e : Fin n → FreeEvent), Measurable fun x : (ℝ × ℝ) × (Fin n → ℝ) =>
    g x.1.1 i x.1.2 (lst x.2 e)

lemma Pair.joint (h : Pair g) (i : ι) (t : ℝ) :
    J16.Joint (fun s ℓ => g s i t ℓ) :=
  fun _ e => (h i _ e).comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

lemma Pair.total (h : Pair g) (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box)
    (lam : Record) (i : ι) :
    Measurable fun y : ℝ × ℝ => hist S b Q lam (g y.1 i y.2) := by
  apply Measurable.ennreal_tsum
  intro n
  apply Measurable.ennreal_tsum
  intro ev
  let m := ((J11.weight_meas hs b Q lam ev).comp
    (measurable_snd (α := ℝ × ℝ))).mul (h i _ ev)
  exact m.lintegral_prod_right

lemma obs [Fintype ι] {f : ι → ℝ → List Ev → ℝ≥0∞} (h : J12.Cost S b Q lam f X) :
    (∑ i, ∫⁻ t in phases, hist S b Q lam (f i t)) ≤
      Fintype.card ι * X * Zfree S b .open_ Q lam := by
  obtain ⟨a,ma,ga,u⟩ := h
  apply le_trans _ (mul_le_mul_right' u _)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← lintegral_mul_const _ (ma i)]
  exact setLIntegral_mono' mp (ga i)

end FH.J24
#print axioms FH.J24.obs

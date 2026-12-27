/- Fubini on the phase and parent list, without a measure on list space. -/
import FH.J14_Cost
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J16
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)
open FH.J14 (Sample)
variable {ι : Type} {x : ℝ≥0∞}


def Joint (f : ℝ → List Ev → ℝ≥0∞) : Prop :=
  ∀ n (e : Fin n → FreeEvent), Measurable fun x : ℝ × (Fin n → ℝ) =>
    f x.1 (lst x.2 e)

variable {f : ℝ → List Ev → ℝ≥0∞}

lemma Joint.meas (m : Joint f) (θ : ℝ) : Meas (f θ) :=
  fun _ e => (m _ e).comp measurable_prodMk_left

def weightN (S : State) (b : V3_D) (Q : Box) (lam : Record)
    (e : Fin n → FreeEvent) (ts : Fin n → ℝ) :=
  weight S.P 0 b (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed ts e

lemma Joint.mul (m : Joint f) (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box)
    (lam : Record) (e : Fin n → FreeEvent) :
    Measurable (Function.uncurry fun t ts => weightN S b Q lam e ts * f t (lst ts e)) :=
  ((J11.weight_meas hs b Q lam e).comp measurable_snd).mul (m _ e)

def term (S : State) (b : V3_D) (Q : Box) (lam : Record)
    (f : ℝ → List Ev → ℝ≥0∞) (e : Fin n → FreeEvent) (t : ℝ) :=
  ∫⁻ ts in simplex Q n, weightN S b Q lam e ts * f t (lst ts e)

lemma Joint.one (m : Joint f) (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box)
    (lam : Record) (e : Fin n → FreeEvent) :
    Measurable (term S b Q lam f e) :=
  (m.mul hs b Q lam e).lintegral_prod_right

lemma Joint.two (m : Joint f) (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box)
    (lam : Record) (n : ℕ) :
    Measurable (fun t => ∑' e : Fin n → FreeEvent, term S b Q lam f e t) :=
  Measurable.ennreal_tsum (fun _ => m.one hs b Q lam _)

lemma Joint.three (m : Joint f) (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box)
    (lam : Record) : Measurable (fun t => hist S b Q lam (f t)) :=
  Measurable.ennreal_tsum (m.two hs b Q lam)

lemma Joint.int (m : Joint f) (hs : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box)
    (lam : Record) :
    (∫⁻ t in phases, hist S b Q lam (f t)) =
      hist S b Q lam (fun ℓ => ∫⁻ t in phases, f t ℓ) := by
  change (∫⁻ t in phases, ∑' n : ℕ, ∑' e : Fin n → FreeEvent, term S b Q lam f e t) = _
  rw [lintegral_tsum fun n => (m.two hs b Q lam n).aemeasurable]
  refine tsum_congr fun n => ?_
  rw [lintegral_tsum fun e => (m.one hs b Q lam e).aemeasurable]
  refine tsum_congr fun e => ?_
  unfold term
  rw [lintegral_lintegral_swap (m.mul hs b Q lam e).aemeasurable]
  refine lintegral_congr fun ts => ?_
  have w : Measurable (fun t => f t (lst ts e)) := (m n e).comp measurable_prodMk_right
  exact lintegral_const_mul _ w

end FH.J16
#print axioms FH.J16.Joint.int

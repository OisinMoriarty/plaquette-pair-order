/- A measurable majorant suffices to sum the costs over slots.
   Comparisons are made on the same full-measure set as registration. -/
import FH.J33_Scale
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J33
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
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}


def flag (P : Params) (m : ℕ) (W : Box) (lam : Record) (ℓ : List Ev)
    (p : Box × Tile) : Prop :=
  Bad P P.h₀ p.1 (J10.read W lam ℓ) p.2 ∧
    extra P m W ℓ p ≤ tol P * p.2.width p.1 ^ 2

abbrev Obs (Q : Box) (k cp : ℕ) := Draw Q.s k cp → ℝ → List Ev → ℝ≥0∞

def Proxy (S : State) (b : V3_D) (Q : Box) (lam : Record) (k : ℕ)
    (hk : 5 ≤ k) (cp : ℕ) (o : Site) (q : J23.Slot) (X : ℝ) : Prop :=
  ∃ f : Obs Q k cp,
    (∀ u t, Meas (f u t)) ∧ J12.Cost S b Q lam f (er X) ∧
    ∀ u t, t ∈ phases → ∀ ℓ, Moves Q ℓ → J20.Valid Q.L1 ℓ →
      let V := plot Q k cp o u t
      let W := coreBox V k hk
      Starts W ℓ →
      er (tick (flag S.P Q.L1 W lam ℓ (addr V k q))) ≤ f u t ℓ

lemma flag_unit (h : 1 ≤ X) : Proxy S b Q lam k hk cp o q X := by
  refine ⟨fun _ _ _ => er 1,fun _ _ _ _ => measurable_const,?_,?_⟩
  · exact J12.of_bound fun _ _ _ => (J11.hist_const _).le.trans
      (mul_le_mul_right' (ENNReal.ofReal_le_ofReal h) _)
  · intro u t _ ℓ _ _ V W _
    unfold tick
    split <;> simp

lemma tolerance (s : Frame P₀ c S Q a b lam C k cp U) :
    0 < tol S.P ∧ tol S.P ≤ 1 ∧ tol S.P = tol P₀ := by
  have x := s.ok.d1.h0pos
  have y := s.ok.d1.h0le
  unfold tol
  exact ⟨by positivity,by linarith,by rw [s.ok.same.h₀]⟩

lemma power (s : Frame P₀ c S Q a b lam C k cp U) :
    1 ≤ Q.s^S.P.σ :=
  Real.one_le_rpow s.size s.ok.exp.σpos.le

end FH.J33
#print axioms FH.J33.flag_unit

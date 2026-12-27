import FH.J23_Cover
import FH.J35_Level
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J35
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

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)

open FH.J33 (flag Obs)
variable {f₁ f₂ : Obs Q k cp} {x₁ x₂ : ℝ≥0∞}

def base (P : Params) (m : ℕ) (V : Box) (k : ℕ) (hk : 5 ≤ k) (lam : Record)
    (ℓ : List Ev) :=
  ∑ p ∈ coreTiles P V k, cold P m (V.s^P.ζ) (coreBox V k hk) lam ℓ p

def bill (P : Params) (d a U H : ℝ) (k : ℕ) :=
  (levels P d k:ℝ) * tariff (coeff U H (tol P)) d (d^P.ζ) (d^P.σ) a k

lemma total (s : Frame P₀ c S Q a b lam C k cp U) (o : Site)
    (p : 0 < H) (thr : 0 ≤ threshold S.P Q.L1)
    (ice : J23.Ice S Q a b lam k cp H) :
    Op S b Q lam k s.hk cp o
      (fun i t ℓ => er (base S.P Q.L1 (plot Q k cp o i t) k s.hk lam ℓ))
      (er (bill S.P Q.s a U H k)) := by
  obtain ⟨Φ,hs⟩ := s.rep
  have z := s.room.1
  have op := Op.sum (I:=Finset.range (levels S.P Q.s k)) hs
    (fun _ h => level s (Finset.mem_range.mp h) o p thr ice)
  refine op.mono (fun i t _ ℓ _ _ _ => ?_) ?_
  · exact J23.sum_er S.P (plot Q k cp o i t) k
      (cold S.P Q.L1 (Q.s^S.P.ζ) (coreBox (plot Q k cp o i t) k s.hk) lam ℓ)
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    exact le_rfl

end FH.J35
#print axioms FH.J35.total

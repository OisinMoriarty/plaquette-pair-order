import FH.J35_Weight
import FH.J35_Sum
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

def cold (P : Params) (m : ℕ) (D : ℝ) (W : Box) (lam : Record) (ℓ : List Ev)
    (p : Box × Tile) :=
  mass D (p.2.width p.1) * tick (flag P m W lam ℓ p)

def term (P : Params) (Q : Box) (lam : Record) (k : ℕ) (hk : 5 ≤ k) (cp : ℕ)
    (o : Site) (q : J23.Slot) : Obs Q k cp :=
  fun i t ℓ =>
    let V := plot Q k cp o i t
    er (cold P Q.L1 (Q.s^P.ζ) (coreBox V k hk) lam ℓ (addr V k q))

lemma one (h : q ∈ slots k j) (p : 0 < Q.s)
    (w : Proxy S b Q lam k hk cp o q X) :
    Op S b Q lam k hk cp o (term S.P Q lam k hk cp o q)
      (er (mass (Q.s^S.P.ζ) (radius Q.s k j)) * er X) := by
  have v : Op S b Q lam k hk cp o (fun i t ℓ =>
      let V := plot Q k cp o i t
      er (tick (flag S.P Q.L1 (coreBox V k hk) lam ℓ (addr V k q)))) (er X) := w
  refine (v.mul _ ENNReal.ofReal_ne_top).mono ?_ le_rfl
  intro i t _ ℓ _ _ _
  let V := plot Q k cp o i t
  have eq : (tile q).width (cell V k q) = radius Q.s k j := width h V
  have pos : 0 ≤ mass (Q.s^S.P.ζ) (radius Q.s k j) := by
    unfold mass J23.radius; positivity
  dsimp only [term, cold, J23.addr]
  rw [eq,ENNReal.ofReal_mul pos]

lemma level (s : Frame P₀ c S Q a b lam C k cp U)
    (l : j < levels S.P Q.s k) (o : Site)
    (p : 0 < H) (thr : 0 ≤ threshold S.P Q.L1)
    (ice : J23.Ice S Q a b lam k cp H) :
    Op S b Q lam k s.hk cp o
      (fun i t ℓ => ∑ q ∈ slots k j, term S.P Q lam k s.hk cp o q i t ℓ)
      (er (tariff (coeff U H (tol S.P)) Q.s (Q.s^S.P.ζ) (Q.s^S.P.σ) a k)) := by
  obtain ⟨Φ,hs⟩ := s.rep
  have z := s.room.1
  let price := fun _ : J23.Slot =>
    er (mass (Q.s^S.P.ζ) (radius Q.s k j)) *
      er (bound (coeff U H (tol S.P)) (Q.s^S.P.σ) a (radius Q.s k j))
  have op := Op.sum (I:=slots k j) (f:=term S.P Q lam k s.hk cp o) (x:=price) hs
    (fun _ h => one h z (J34.slot s l h o p thr ice))
  refine op.mono (fun _ _ _ _ _ _ _ => le_rfl) ?_
  exact sum_bound z (by positivity) (by positivity)
    (J33.coeff_pos s.up p (tolerance s).1).le a k j

end FH.J35
#print axioms FH.J35.level

/- A Meas envelope allows arbitrary predicates on the full-probability sector
   and sums over a finite index set without requiring joint measurability. -/
import FH.J34_Slot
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

def Op (S : State) (b : V3_D) (Q : Box) (lam : Record) (k : ℕ)
    (hk : 5 ≤ k) (cp : ℕ) (o : Site) (f : Obs Q k cp) (x : ℝ≥0∞) : Prop :=
  ∃ g : Obs Q k cp,
    (∀ u t, Meas (g u t)) ∧ J12.Cost S b Q lam g x ∧
    ∀ u t, t ∈ phases → ∀ ℓ, Moves Q ℓ → J20.Valid Q.L1 ℓ →
      Starts (coreBox (plot Q k cp o u t) k hk) ℓ →
      f u t ℓ ≤ g u t ℓ

lemma Op.cost (h : Op S b Q lam k hk cp o f₁ x₁) (e : Exact Q) :
    J12.Cost S b Q lam f₁ x₁ := by
  obtain ⟨g,_,c,w⟩ := h
  exact c.mono (fun u t ht => J22.mono_ae (coreBox (plot Q k cp o u t) k hk) e
    fun ℓ _ => w u t ht ℓ) le_rfl

lemma Op.mono (h : Op S b Q lam k hk cp o f₁ x₁)
    (le : ∀ u t, t ∈ phases → ∀ ℓ, Moves Q ℓ → J20.Valid Q.L1 ℓ →
      Starts (coreBox (plot Q k cp o u t) k hk) ℓ → f₂ u t ℓ ≤ f₁ u t ℓ) (p : x₁ ≤ x₂) :
    Op S b Q lam k hk cp o f₂ x₂ := by
  obtain ⟨g,m,c,w⟩ := h
  exact ⟨g,m,c.mono (fun _ _ _ => le_rfl) p,
    fun u t ht ℓ a b d => (le u t ht ℓ a b d).trans (w u t ht ℓ a b d)⟩

lemma Op.mul (h : Op S b Q lam k hk cp o f₁ x₁) (c : ℝ≥0∞) (z : c ≠ ⊤) :
    Op S b Q lam k hk cp o (fun u t ℓ => c * f₁ u t ℓ) (c*x₁) := by
  obtain ⟨g,m,cost,w⟩ := h
  exact ⟨fun u t ℓ => c * g u t ℓ,fun u t _ ev => measurable_const.mul (m u t _ ev),
    cost.mul c z,fun u t ht ℓ a b d => mul_le_mul_left' (w u t ht ℓ a b d) c⟩

lemma Op.add (h : Op S b Q lam k hk cp o f₁ x₁) (h' : Op S b Q lam k hk cp o f₂ x₂)
    (hs : FH.KQ.Sup S Φ) :
    Op S b Q lam k hk cp o (fun u t ℓ => f₁ u t ℓ + f₂ u t ℓ) (x₁+x₂) := by
  obtain ⟨g,m,c,w⟩ := h
  obtain ⟨g',m',c',w'⟩ := h'
  exact ⟨fun u t ℓ => g u t ℓ + g' u t ℓ,
    fun u t _ ev => (m u t _ ev).add (m' u t _ ev),
    c.add c' hs (fun u t _ => m u t),
    fun u t ht ℓ a b d => add_le_add (w u t ht ℓ a b d) (w' u t ht ℓ a b d)⟩

end FH.J35
#print axioms FH.J35.Op.cost
#print axioms FH.J35.Op.add

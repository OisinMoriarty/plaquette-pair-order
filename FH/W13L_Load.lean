/-
FH.W13L_Load. Decay before multiplying by the flagged label.
(Copy of FH.W13_Load for an arbitrary jet norm Jet.nm of the class Wt.)
-/
import FH.W13_LocNorm
import FH.W13L_Trial
import FH.W13_Bare
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.W13.L
open Classical
open FH.C FH.PB FH.R5 FH.R6 FH.R6.CN FH.BR FH.B
open FH.C86Z (IntJ intJ)
open FH.W13.Slot (vacant)
local notation "er" => ENNReal.ofReal

variable {α : Type} [Fintype α] [Wt α]
variable {M : PM} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {g : ℝ}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ B : ℝ}
  {j : ℕ} {U : Pot M}
  {L : Label M g} {Q : M.Cb} {e : M.Ext} {G : ML M} {ω : M.Hist}
  {r C : ℝ} {n : ℕ} {q : Tr M n} {i : Fin n}

def growth (C : ℝ) := 3 * Real.exp 1 * C^4
theorem growth_nn (C : ℝ) : 0 ≤ growth C := by unfold growth; positivity

/-- K counts ordinary events and k counts marks. The positive-order part
absorbs the varying density and all old potentials. -/
def Load (C r K k : ℝ) (z : ℂ) (W : Jet α) : Prop :=
  ∃ (m : ℕ) (X : Fin m → Jet α) (V : Jet α),
    W = Jet.bare Finset.univ X V ∧ V vacant = z ∧ (∀ i, X i vacant = 0) ∧
    ∑ i, (X i).nm ≤ C * (1 + r^3 + K + k) ∧
    (Jet.part V).nm ≤ C * (1 + r^3 + K + k)

theorem Load.const {K k : ℝ} {z : ℂ} {W : Jet α} (h : Load C r K k z W) :
    W vacant = Complex.exp z := by
  obtain ⟨m,X,V,rfl,rfl,hx,_⟩ := h
  exact Jet.bare_vacant _ (fun i _ => hx i)

theorem Load.control {K k : ℝ} {z : ℂ} {W : Jet α} (h : Load C r K k z W)
    (hC : 1 ≤ C) (hr : 0 ≤ r) (hK : 0 ≤ K) (hk : 0 ≤ k) :
    W.nm ≤ Real.exp z.re * (growth C * (1+r^3+K+k)^4) := by
  obtain ⟨m,X,V,rfl,rfl,hx,ho,hv⟩ := h
  have hb : 1 ≤ C * (1+r^3+K+k) :=
    one_le_mul_of_one_le_of_one_le hC (by linarith [pow_nonneg hr 3])
  exact (Jet.nbare_bound hb (fun i _ => hx i) ho hv).trans_eq (by unfold growth; ring)

def GoodWeight (C r : ℝ) (Ki : M.Cb → M.Hist → ℕ) (U : Pot M)
    (Q : M.Cb) (G : ML M) (ω : M.Hist) (W : Jet α) : Prop :=
  Load C r (Ki Q ω) (M.kE G) (U.on (M.cells Q) 0 ω G) W

theorem GoodWeight.control {W : Jet α} (hw : GoodWeight C r Ki U Q G ω W)
    (hC : 1 ≤ C) (hr : 0 ≤ r) :
    W.nm ≤ Real.exp (U.on (M.cells Q) 0 ω G).re *
      (growth C * (1+r^3+Ki Q ω+M.kE G)^4) :=
  Load.control hw hC hr (by positivity) (by positivity)

theorem GoodWeight.er {W : Jet α} (hw : GoodWeight C r Ki U Q G ω W)
    (hC : 1 ≤ C) (hr : 0 ≤ r) :
    er W.nm ≤ FH.R6.E0 U Q G ω * er (growth C * (1+r^3+Ki Q ω+M.kE G)^4) := by
  exact (ENNReal.ofReal_le_ofReal (hw.control hC hr)).trans_eq
    (ENNReal.ofReal_mul (Real.exp_pos _).le)

#print axioms GoodWeight.control
end FH.W13.L

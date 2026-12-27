/-
Pointwise bridge at the zero prefix with the integer convention.
At positive stages only the exterior energy comparison remains here.
-/
import FH.Charts_Graph
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Charts
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Wire Classical
open FHG (V3)
variable {d J : ℕ} [NeZero d] [NeZero J] {Q : Box} {V : CbB d J}
variable {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
variable {x y : Pl d} {t : ℝ} {j : Fin J}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {hor : Bool} {e : ExB d J}
variable {u : Fin n → V3} {ρ : Fin n → ℝ}

theorem built (hD : s.D.Good) (h : Input s k hor V e G u ρ) : Built V G :=
  build (diagram_all hD (b:=s.b) (ε:=s.q.ε) (P:=s.P) (hor:=hor)
      (κ:=s.c.κ) (g:=s.g) h.mark) (fun z hz => (h.depth _ hz).2)

def Energy (s : Data) (k : ℕ) : Prop :=
  ∀ d J [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
    ∀ (V : CbB d J) e G n (u : Fin n → V3) ρ, Input s k hor V e G u ρ →
      ∀ Γ, Presents V G Γ → Supported G Γ →
        ∃ ξ C, FHGR.U.ExtOk ξ V.1 (rcB V.1 e) ∧
          Above s k hor V G e Γ ξ C ∧ Below s k hor V e ξ C

theorem zero_energy (s : Data) : Energy s 0 := by
  intro d J _ _ hor _ V e G n u ρ _ Γ _ _
  exact ⟨.open_,0,trivial,zero_above s hor V G e Γ,zero_below s hor V e⟩

theorem c12 (hD : s.D.Good) (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (hc : Scales s) (lc : s.LC k) (he : Energy s k) : s.C12 k := by
  intro d J _ _ hor hp
  refine c12_path hv prev hc lc hp hor ?_
  intro V e G n u ρ h
  obtain ⟨Γ,hg,hs⟩ := built hD h
  obtain ⟨ξ,C,ho,ha,hb⟩ := he d J hor hp V e G n u ρ h Γ hg hs
  exact ⟨Γ,ξ,C,hg,hs,ho,ha,hb⟩

theorem base_c12 (hD : s.D.Good) (hv : s.Valid) (hc : Scales s)
    (lc : s.LC 0) : s.C12 0 :=
  c12 hD hv (fun _ h => False.elim (Nat.not_lt_zero _ h)) hc lc (zero_energy s)

theorem all (hD : s.D.Good) (hv : s.Valid) (hc : Scales s)
    (lc : ∀ j ≤ k, s.LC j)
    (he : ∀ j ≤ k, 0 < j → (∀ i < j, s.Good i) → Energy s j) : s.Good k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prev : ∀ j < k, s.Good j := fun j hj =>
      ih j hj (fun i hi => lc i (by omega))
        (fun i hi => he i (by omega))
    have en : Energy s k := by
      rcases Nat.eq_zero_or_pos k with rfl|hk
      · exact zero_energy s
      · exact he k le_rfl hk prev
    intro d J _ _ hor hp
    exact ⟨c12 hD hv prev hc (lc k le_rfl) en d J hor hp,
      hv.lower prev (lc k le_rfl) hp hor⟩
end FH.RiskH.Charts
#print axioms FH.RiskH.Charts.base_c12
#print axioms FH.RiskH.Charts.all


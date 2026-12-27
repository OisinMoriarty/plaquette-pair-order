/-
Prove the requested C12 inequality at every input having sufficient
graph/flag allowance. The two empty lists are a literal equality.
The realized condition is internal to the proof.
-/
import FH.Window_Budget
import FH.Charts_Base
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Window
open FH.R6 FH.R6.CN FH.BR Classical
variable {c : Cst} {R₀ : ℝ} {j k : ℕ}
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (er V3)
variable {s : Data} {n : ℕ}
variable {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool}
variable {V : CbB d J} {e : ExB d J} {G : Finset (MkB d J)}
variable {x : Fin n → V3} {ρ : Fin n → ℝ} {Γ : FHG.Graph}

def Bound (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (e : ExB d J)
    (G : Finset (MkB d J)) (x : Fin n → V3) (ρ : Fin n → ℝ) :=
  let M := s.M d J hor
  (∫⁻ ω, dens s k hor V G ω * ∏ i, ∫⁻ t, er (M.fail s.g t ω G)
    ∂M.trLaw (x i) (ρ i) (M.nT s.g (ρ i)) ∂kerC s.P s.g V.1 G e) ≤
    (∫⁻ ω : HB d J, dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e) *
      unitPrice s G (total ρ)

theorem paid (hD : s.D.Good) (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (hp : s.Period k d J) (hc : Scales s) (lc : s.LC k)
    (h : Input s k hor V e G x ρ) (hb : Paid s k G (total ρ)) :
    Bound s k hor V e G x ρ := by
  obtain ⟨Γ,hg,hs⟩ := Charts.built hD h
  have hm := (hv.base k d J hor hp).1
  refine avg_le hm x ρ G (h.law hc hp) (dens_meas hv prev hp hor V G) (fun v => ?_)
  exact fixed hv prev hp hc lc h hg hb (missAll_meas hm x ρ G (h.law hc hp) v)
    (fits (by linarith [V.2.2.1]) (allowed h hc hp) _ v)
    (covers hv hp hor (h.radius hc) (h.period hc hp) h.sep (transfer h hc hp hg hs) v)

theorem empty (x : Fin 0 → V3) (ρ : Fin 0 → ℝ) :
    Bound s k hor V e ∅ x ρ := by
  simp [Bound,unitPrice,countE,total,er]

theorem at_period (_hp : s.Period k d J) (hor : Bool)
    (hh : ∀ (V : CbB d J) e G n (x : Fin n → V3) ρ, Input s k hor V e G x ρ →
      Bound s k hor V e G x ρ) :
    FH.CN.C12At (s.M d J hor) (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl := by
  intro V e h1 h2 ha _ G n x ρ hm hd hr hx hj hs
  change CbB d J at V
  change ExB d J at e
  change Finset (MkB d J) at G
  by_cases he : Realized (s.M d J hor) V e
  · exact hh V e G n x ρ ⟨h1,h2,ha,he,hm,hd,hr,hx,hj,hs⟩
  · have hi : Interior V.1 G := fun z hz =>
      (show 0 < V.1.s / 6 by linarith [V.2.2.1]).trans_le (hd z hz).2
    have hz : (s.M d J hor).ker s.g V G e = 0 := inactive hor ha.1 hi he _
    rw [hz,lintegral_zero_measure]
    exact zero_le _

end FH.RiskH.Window
#print axioms FH.RiskH.Window.paid
#print axioms FH.RiskH.Window.at_period

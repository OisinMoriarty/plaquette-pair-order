/-
Convergence of the true numerator, then of the guarded quotient. No
assumption on how close the quotient is to the corresponding limit.
-/
import FH.Clip_NP_Lens_Relay
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

variable {M : PM} {g : ℝ}
  {A : Finset M.Cell → M.Hist → M.Hist → Prop}
  {U : Pot M} {F : Fam M g} {L : Label M g} {j : ℕ} {x : M.Pt}
  {G : ML M} {Q : M.Cb} {n : ℕ} {q : Tr M n}
  (f : Basis A j U F)
local notation "Rj" => f.c.Rj f.R₀ j

variable {f} {a : M.Hist} {b : ℕ → M.Hist} {Slip : M.Hist → (ℕ → M.Hist) → Prop}
  {i : Fin n} (r : Relay f L q i G a b Slip)
include r

theorem Relay.num (e : f.Fit L)
    (ha : M.adm g (q.2 i) (extAt q i G a)) (hp : M.plain (q.2 i) (extAt q i G a)) :
    Tendsto (fun m => Nint U L 0 q i (extAt q i G (b m))) atTop
      (𝓝 (Nint U L 0 q i (extAt q i G a))) := by
  obtain ⟨t⟩ := has_test f e
  haveI := pi_prob e.o
  simp_rw [t.int]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun _ => f.E * L.A * (KK f.c g (q.2 i) (extAt q i G a)).toReal)
    (Filter.Eventually.of_forall fun m => (t.meas2 _ _ _).aestronglyMeasurable)
    (r.same.mono fun m hm => t.valid.mono fun θ hθ => t.inner r.tq i ha hp hm hθ)
    (integrable_const _) (t.valid.mono fun θ ht => r.one t ht)

theorem Relay.ratio (e : f.Fit L) (hm : ¬ M.has (M.B L.anchor (4 * Rj)) G) :
    Tendsto (fun m => GAi U L 0 q i (b m) G) atTop (𝓝 (GAi U L 0 q i a G)) := by
  have hp := CN.plainQ f.md f.hc f.th (r.tq i) hm a
  simp only [GAi]
  by_cases ha : M.adm g (q.2 i) (extAt q i G a)
  · have t := (r.num e ha hp).div r.den (f.dnz (r.tq i) a G ha hp)
    rw [if_pos ha]
    exact t.congr' (r.adm.mono fun m h => by dsimp only; rw [if_pos (Eq.mp h ha)]; rfl)
  · rw [if_neg ha]
    exact tendsto_const_nhds.congr' (r.adm.mono fun m h => by dsimp only; rw [if_neg (fun he => ha (Eq.mpr h he))])
end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.Relay.ratio

/-
Toll, part 4. The rate 1/10 at a regular exterior from CompareAt, and the sliced comparison.
-/
import FH.Toll_Need
import FH.Rim_Reserve
import FH.Charts_Base
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Toll
open FH.R6 FH.R6.CN FH.HI FH.RiskH.NP.General Classical
open FH.RiskH.Marked (countE Presents Covers dens prob graph_lc)
open FH.RiskH.Tests
open FHG (V3)
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k n : ℕ} {hor : Bool}
variable {V : CbB d J} {e : ExB d J} {G : Finset (MkB d J)} {x : Fin n → V3} {ρ : Fin n → ℝ}

theorem ready_fine (h : NP.Pure.Ready s.g V e) : Fine s.g e.2.2.1 := by
  obtain ⟨w,G₁,rfl,_,hw⟩ := h
  exact hw.ext V.1 G₁

/-- The averaging over trial conventions, with a density measurable only on Fine histories. -/
theorem average (hv : s.Valid) (hp : s.Period k d J) (hc : Scales s)
    (prev : ∀ j < k, General.Good s j) (h : Input s k hor V e G x ρ)
    (hfe : Fine s.g e.2.2.1) {B : ℝ≥0∞}
    (hB : ∀ v, (∫⁻ ω : HB d J, dens s k hor V G ω * missAll (s.M d J hor) s.g x ρ G v ω
      ∂kerC s.P s.g V.1 G e) ≤ B) :
    FH.RiskH.NP.Lens.fill s k hor V G (FH.RiskH.NP.Lens.miss (s.M d J hor) s.g G x ρ) e ≤ B := by
  unfold FH.RiskH.NP.Lens.fill FH.RiskH.NP.Lens.miss
  rw [same hfe V G _ 0]
  have eq (W : HB d J → ℝ≥0∞) :
      (fun ω : HB d J => if ω ∈ chosen s.g d J then dens s k hor V G ω * W ω else 0) =
      fun ω => (if ω ∈ chosen s.g d J then dens s k hor V G ω else 0) * W ω := by
    funext ω; split_ifs <;> simp
  rw [eq]
  refine avg_le (hv.base k d J hor hp).1 x ρ G (h.law hc hp) (dens_ext hv prev hp hor V G 0) fun v => ?_
  have hv' := hB v
  rw [same hfe V G _ 0,eq] at hv'
  exact hv'

theorem rate_of (hD : s.D.Good) (f : Facts s) (hp : s.Period k d J)
    (prev : ∀ j < k, General.Good s j) (lc : s.LC k) (c : CompareAt s k)
    (h : Input s k hor V e G x ρ) (r : NP.Pure.Ready s.g V e) (non : G ≠ ∅ ∨ 0 < n) :
    NP.Rim.rate (1/10) s k hor V e G x ρ := by
  have hv := f.valid
  have hc := f.scales
  obtain ⟨Γ,hg,hs⟩ := Charts.built hD h
  obtain ⟨ξ,C,A,hA,he,ha,hb⟩ := c d J hor hp V e G n x ρ h r non Γ hg hs
  have hfe := ready_fine r
  have hm := (hv.base k d J hor hp).1
  refine average hv hp hc prev h hfe fun v => ?_
  have cov := covers hv hp hor (h.radius hc) (h.period hc hp) h.sep (transfer h hc hp hg hs) v
  have fit := fits (by linarith [V.2.2.1]) (allowed h hc hp) (localPhase V.1 d ∘ x) v
  have num := numerator hv prev hp h.adm hfe h.mark (fun z hz => (h.depth z hz).1) h.interior hg ha
    (missAll_meas hm x ρ G (h.law hc hp) v) cov
  rw [show C + A + 3 * (countE G : ℝ) / 4 = C + 3 * countE G / 4 + A by ring] at num
  exact FH.RiskH.Rim.settle hc f.half (h.total_nn hc) hg.cnt hA num
    (zplain_cost hv prev _ _ _ hg.ok.noiso _ _)
    (graph_lc hv lc h.lo h.hi h.adm hg he fit)
    (denominator hv prev hp h.adm hfe h.realized hb)

theorem sliced_of (hD : s.D.Good) (f : Facts s) (hp : s.Period k d J)
    (prev : ∀ j < k, General.Good s j) (lc : s.LC k) (c : CompareAt s k) :
    NP.Rim.sliced true s k d J hor :=
  NP.Pure.reduce f.valid hp f.scales prev fun _ _ _ _ _ _ _ h r non =>
    rate_of hD f hp prev lc c h r non

end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.average
#print axioms FH.RiskH.NP.Toll.sliced_of

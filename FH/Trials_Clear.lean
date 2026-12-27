/-
MSep excludes retained edge markers at every trial wall. The only remaining
placement hypothesis is a comparison of ordinary wall admissions.
-/
import FH.Trials_Point
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Tests
open FH.R6 FH.RiskH.Bridge FH.RiskH.Marked Classical
open FHG (er)
variable {M : PM} {g : ℝ} {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
variable {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
variable {c : Cst} {C₅ R₀ : ℝ}
open FHG (V3)
variable {a b : V3} {r : ℝ} {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {ω : HB d J} {v : Cv8}
open FH.R6.CN (Data)
variable {s : Data} {k n : ℕ} {V : CbB d J} {e : ExB d J} {Γ : FHG.Graph}
variable {ph : Phase} {rec : Box → Record}

def Separated (G : Finset (MkB d J)) (a : V3) (r : ℝ) : Prop :=
  ∀ z ∈ G, z.cell ∈ Bl a (16*r) → z.cell ∈ Bl a (r/20)

theorem clear (hr : 3000 ≤ r) (hs : Separated G a r) {Q : Box} (ht : Tb a r Q)
    (ω : HB d J) : plB Q (extC Q ω.1 G) := by
  intro z hz _ hc
  obtain ⟨hz,hz'⟩ := Finset.mem_filter.mp hz
  obtain ⟨h₁,h₂⟩ := trialC (d:=d) (J:=J) ht hr
  have hm := (Finset.mem_filter.mp (h₁ hc)).2
  have hn := hs z hz (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hm.trans (by linarith)⟩)
  exact hz' (lt_of_lt_of_le (by linarith [ht.s1]) (h₂ z.cell hn).2)

def Walls (a b : V3) (r : ℝ) (v : Cv8) (ph : Phase) (P : Params) (g : ℝ)
    (rec : Box → Record) (G : Finset (MkB d J)) (ω : HB d J) : Prop :=
  ∀ᵐ u ∂volume.restrict (Set.Icc r (2*r)),
    ∀ᵐ z ∂volume.restrict (FHG.cubeS (1/8) u),
    Admitted P (FHG.Hof g) (FHG.cand ph b u z) (rec (FHG.cand ph b u z)) →
      let Q := FHG.cand (phs v) a u z
      Admitted P (FHG.Hof g) Q (rcB Q (extC Q ω.1 G))

theorem lifts_of_walls (hor : Bool) (hr : 3000 ≤ r) (hp : 200 * r ≤ min (d:ℝ) J)
    (hs : Separated G a r) (hw : Walls a b r v ph P g rec G ω) :
    Lifts a b r v ph P g rec (accepted (pmC d J P hor) g G ω) := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,hw] with u hu hu'
  filter_upwards [ae_restrict_mem (cube_meas u),hu'] with z hz hz'
  intro ha
  have ht := tb_cand (phs v) a (by linarith : 0 < r) hu.1 hu.2 hz
  exact ⟨⟨_,ht.cube (by linarith) hp hr⟩,
    ⟨Rok_ext _ ω G,clear hr hs ht ω,hz' ha⟩,rfl⟩

theorem one_bound (hv : s.Valid) (hper : s.Period k d J) (hor : Bool)
    (hr : 3000 ≤ r) (hp : 200 * r ≤ min (d:ℝ) J) (hs : Separated G a r)
    (hw : Walls a b r v ph s.P s.g rec G ω) :
    miss (s.M d J hor) s.g a r ((s.M d J hor).nT s.g r) G v ω ≤
      (unitFlag b r ph).probR s.P (FHG.Hof s.g) rec :=
  miss_le hr hp (accepted_meas (hv.base k d J hor hper).1 G ω)
    (lifts_of_walls hor hr hp hs hw)

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.one_bound


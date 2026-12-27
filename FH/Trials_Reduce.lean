/-
A complete analytic reduction of C12At. The residual certificate contains
no estimates on partition functions, expectations or trial probabilities.
-/
import FH.Trials_Many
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
variable {x y : Fin n → V3} {ρ : Fin n → ℝ} {ψ : Fin n → Cv8 → Phase}

structure Scales (s : Data) : Prop where
  lam : 0 ≤ s.q.Λ
  up : s.q.Λ + 2 ≤ s.c.Ccl
  low : s.c.ccl ≤ 1
  min : 3000 ≤ s.c.r₀
  rad : s.q.r₀ ≤ s.c.r₀
  big : 2 ≤ (s.P.K : ℝ)
  fit : s.P.K ≤ s.c.K

structure Input (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J)
    (e : ExB d J) (G : Finset (MkB d J)) (x : Fin n → V3) (ρ : Fin n → ℝ) : Prop where
  lo : s.R k ≤ V.1.s
  hi : V.1.s ≤ 2 * s.R k
  adm : adC s.P s.g V.1 e
  realized : FH.R6.CN.Realized (s.M d J hor) V e
  mark : Spn (s.initial d J hor) (cls' V.1) G
  depth : ∀ z ∈ G, z.cell ∈ cls' V.1 ∧ V.1.s / 6 ≤ dep V.1 z.cell
  scale : ∀ i, s.c.r₀ ≤ ρ i ∧ ρ i ≤ V.1.s / s.c.K
  bound : ∀ i, ∀ z ∈ Bl (d:=d) (J:=J) (x i) (16 * ρ i),
    z ∈ cls' V.1 ∧ V.1.s / 6 ≤ dep V.1 z
  disj : ∀ i j, i ≠ j → Disjoint (Bl (d:=d) (J:=J) (x i) (16 * ρ i)) (Bl (x j) (16 * ρ j))
  sep : ∀ i, Separated G (x i) (ρ i)

variable (h : Input s k hor V e G x ρ)
include h

theorem Input.interior : Interior V.1 G :=
  fun z hz => (show 0 < V.1.s / 6 by linarith [V.2.2.1]).trans_le (h.depth z hz).2

theorem Input.radius (hc : Scales s) (i) : 3000 ≤ ρ i := hc.min.trans (h.scale i).1

theorem Input.rad_ok (hc : Scales s) (i) : s.q.r₀ ≤ ρ i ∧ ρ i ≤ V.1.s / s.P.K :=
  ⟨hc.rad.trans (h.scale i).1,(h.scale i).2.trans
    (div_le_div_of_nonneg_left (by linarith [V.2.2.1]) (by linarith [hc.big]) hc.fit)⟩

theorem Input.period (hc : Scales s) (hp : s.Period k d J) (i) :
    200 * ρ i ≤ min (d:ℝ) J := by
  have hle := (h.rad_ok hc i).2.trans (div_le_div_of_nonneg_left
    (by linarith [V.2.2.1]) (by norm_num : (0:ℝ) < 2) hc.big)
  exact le_min (by linarith [h.hi,hp.hd]) (by linarith [h.hi,hp.hJ])

theorem Input.total_nn (hc : Scales s) : 0 ≤ total ρ :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (by linarith [h.radius hc i]) _

theorem Input.law (hc : Scales s) (hp : s.Period k d J) (i) (v : Cv8) :
    IsProbabilityMeasure ((s.M d J hor).law v (x i) (ρ i)) :=
  (lawC v (x i) (h.radius hc i) (h.period hc hp i)).1

omit h in
def Certificate (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (e : ExB d J)
    (G : Finset (MkB d J)) (x : Fin n → V3) (ρ : Fin n → ℝ) : Prop :=
  ∃ (Γ : FHG.Graph) (ξ : FHG.ExtM) (C : ℝ) (y : Fin n → V3) (ψ : Fin n → Cv8 → Phase),
    Presents V G Γ ∧ FHGR.U.ExtOk ξ V.1 (rcB V.1 e) ∧
    Above s k hor V G e Γ ξ C ∧ Below s k hor V e ξ C ∧ Allowed s V.1 y ρ ∧
    Transfer s V e G Γ x y ρ ψ

theorem Input.estimate (hv : s.Valid) (prev : ∀ j < k, s.Good j)
    (hp : s.Period k d J) (hc : Scales s) (lc : s.LC k)
    (hh : Certificate s k hor V e G x ρ) :
    let M := s.M d J hor
    (∫⁻ ω, dens s k hor V G ω * ∏ i, ∫⁻ t, er (M.fail s.g t ω G)
      ∂M.trLaw (x i) (ρ i) (M.nT s.g (ρ i)) ∂kerC s.P s.g V.1 G e) ≤
      (∫⁻ ω : HB d J, dens s k hor V ∅ ω ∂kerC s.P s.g V.1 ∅ e) * unitPrice s G (total ρ) := by
  obtain ⟨Γ,ξ,C,y,ψ,hu,he,ha,hb,hf,ht⟩ := hh
  have hm := (hv.base k d J hor hp).1
  refine avg_le hm x ρ G (h.law hc hp) (dens_meas hv prev hp hor V G) (fun v => ?_)
  exact c12_fixed hv prev hp lc hc.lam hc.up hc.low h.lo h.hi h.adm h.mark
    (fun z hz => (h.depth z hz).1) h.interior hu he ha hb (h.total_nn hc)
    (missAll_meas hm x ρ G (h.law hc hp) v) (fits (by linarith [V.2.2.1]) hf ψ v)
    (covers hv hp hor (h.radius hc) (h.period hc hp) h.sep ht v)

omit h in
theorem c12_of_cert (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hc : Scales s)
    (lc : s.LC k) (hp : s.Period k d J) (hor : Bool)
    (hh : ∀ (V : CbB d J) e G n (x : Fin n → V3) ρ, Input s k hor V e G x ρ →
      Certificate s k hor V e G x ρ) :
    FH.CN.C12At (s.M d J hor) (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl := by
  intro V e h1 h2 ha _ G n x ρ hm hd hr hx hj hs
  change CbB d J at V
  change ExB d J at e
  change Finset (MkB d J) at G
  by_cases he : FH.R6.CN.Realized (s.M d J hor) V e
  · have h : Input s k hor V e G x ρ := ⟨h1,h2,ha,he,hm,hd,hr,hx,hj,hs⟩
    exact h.estimate hv prev hp hc lc (hh V e G n x ρ h)
  · have hi : Interior V.1 G := fun z hz =>
      (show 0 < V.1.s / 6 by linarith [V.2.2.1]).trans_le (hd z hz).2
    have hz : (s.M d J hor).ker s.g V G e = 0 := inactive hor ha.1 hi he _
    rw [hz,lintegral_zero_measure]
    exact zero_le _

end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.c12_of_cert


/-
The flags and their transfer are now consequences. In particular the
fixed convention of a trial sequence is adjusted only once by its centre,
and each flag contributes precisely the stipulated failure exponent.
-/
import FH.Trials_Supported
import FH.Cut_Stage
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
open FH.RiskH.Translate FH.HX.Sh
variable {Q : Box} {z : Site} {j : ℤ}

theorem transfer (h : Input s k hor V e G x ρ) (hc : Scales s) (hp : s.Period k d J)
    (hg : Presents V G Γ) (hs : Supported G Γ) :
    Transfer s V e G Γ x (center V.1 d J ∘ x) ρ (localPhase V.1 d ∘ x) := by
  intro m ts ev w σ ht hf _ ha hk i v
  let u₀ := center V.1 d J (x i)
  let p := localPhase V.1 d (x i) v
  have hr := h.radius hc i
  have hin : FHG.Q3 u₀ (16 * ρ i) ⊆ V.1.gset := (allowed h hc hp).inside i
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hpos : 0 < u := by linarith [hu.1]
  filter_upwards [ae_restrict_mem (cube_meas u),typical J (filled V G e ev w ts) p u₀ u hpos]
    with c hmem hy
  intro had
  have hb := tb_cand p u₀ (by linarith : 0 < ρ i) hu.1 hu.2 hmem
  have hx := no_cross hs hg.ok (h.sep i) hr (center_zero V.1 d J (x i)) hb (h.period hc hp i)
  have hm := related h.adm h.interior hg.unit ht hf ha hk σ (nested hin hr hb)
    (chart_per V.1 (x i)) hy hx
  dsimp only
  rw [← trial V.1 d J (x i) v u c]
  exact hm.admitted had

def PathPlan (s : Data) (k : ℕ) (hor : Bool) (V : CbB d J) (e : ExB d J)
    (G : Finset (MkB d J)) :=
  ∃ Γ ξ C, Presents V G Γ ∧ Supported G Γ ∧ FHGR.U.ExtOk ξ V.1 (rcB V.1 e) ∧
    Above s k hor V G e Γ ξ C ∧ Below s k hor V e ξ C

theorem certificate (h : Input s k hor V e G x ρ) (hc : Scales s) (hp : s.Period k d J)
    (hplan : PathPlan s k hor V e G) : Certificate s k hor V e G x ρ := by
  obtain ⟨Γ,ξ,C,hg,hs,he,ha,hb⟩ := hplan
  exact ⟨Γ,ξ,C,_,_,hg,he,ha,hb,allowed h hc hp,transfer h hc hp hg hs⟩

theorem c12_path (hv : s.Valid) (prev : ∀ j < k, s.Good j) (hc : Scales s)
    (lc : s.LC k) (hp : s.Period k d J) (hor : Bool)
    (plan : ∀ (V : CbB d J) e G n (x : Fin n → V3) ρ, Input s k hor V e G x ρ →
      PathPlan s k hor V e G) :
    FH.CN.C12At (s.M d J hor) (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl :=
  c12_of_cert hv prev hc lc hp hor fun V e G n x ρ h =>
    certificate h hc hp (plan V e G n x ρ h)

theorem c12_zero (hv : s.Valid) (hc : Scales s) (lc : s.LC 0)
    (hp : s.Period 0 d J) (hor : Bool)
    (plan : ∀ (V : CbB d J) e G n (x : Fin n → V3) ρ, Input s 0 hor V e G x ρ →
      ∃ Γ, Presents V G Γ ∧ Supported G Γ) :
    FH.CN.C12At (s.M d J hor) (Spn (s.initial d J hor)) s.g (s.R 0)
      (s.S d J hor 0).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl := by
  refine c12_path hv (fun _ h => False.elim (Nat.not_lt_zero _ h)) hc lc hp hor ?_
  intro V e G n x ρ h
  obtain ⟨Γ,hg,hs⟩ := plan V e G n x ρ h
  exact ⟨Γ,.open_,0,hg,hs,trivial,zero_above s hor V G e Γ,zero_below s hor V e⟩
end FH.RiskH.Tests
#print axioms FH.RiskH.Tests.transfer
#print axioms FH.RiskH.Tests.c12_path
#print axioms FH.RiskH.Tests.c12_zero


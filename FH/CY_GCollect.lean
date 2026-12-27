/-
A common index for the two integrals. Every legal free event retains its original clock and reference measure.
-/
import FH.CY_GPay
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.RiskH.Wire FH.RiskH.Charts
open FH.RiskH.Marked FH.RiskH.Tests FH.RiskH.Bridge
open FHG (tbox redT)
variable {d J : ℕ} {G : Finset (MkB d J)} {m p q : MkB d J} {l : List (Leg d J)}
  {x y : Pl d} {t : ℝ} {j : Fin J}

variable [NeZero d] {n : ℕ} {P : Params} {g : ℝ} {f : FHG.Fld}
  {ts : Fin n → ℝ} {ev : Fin n → EvT d} {w : PA.KT d} {Γ : FHG.Graph}
  {ω : Hs d}

open FH.R4 (TV chain Srt Dst One)
open FH.PD (hc)
variable {L : List Timed} {a : ℝ × Ac d} {z : Site}

variable [NeZero J]

open FH.PD (taR wR)
open FHG (er)

open FH.AR (Simp simp_meas)
open FHG (THist weightT skewF)
variable {Φ : FHG.MPot} {A : HB d J → ℝ≥0∞} {B : FHG.THist → ℝ≥0∞}

abbrev Integrand (d : ℕ) := PA.KT d → ∀ n : ℕ, (Fin n → EvT d) → (Fin n → ℝ) → ℝ≥0∞

def collect (J : ℕ) (H : Integrand d) : ℝ≥0∞ :=
  ∑ w, ∑' n, ∑ ev, ∫⁻ ts in Simp n J, H w n ev ts

omit [NeZero d] [NeZero J] in
theorem collect_mono {A B : Integrand d}
    (h : ∀ w n ev ts, ts ∈ Simp n J → A w n ev ts ≤ B w n ev ts) :
    collect J A ≤ collect J B := by
  refine Finset.sum_le_sum fun w _ => ENNReal.tsum_le_tsum fun n =>
    Finset.sum_le_sum fun ev _ => lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (simp_meas n (J:ℝ))] with ts ht using h w n ev ts ht

omit [NeZero d] [NeZero J] in
theorem collect_mul (H : Integrand d) (J : ℕ) (t : ℝ) :
    er t * collect J H = collect J (fun w n ev ts => er t * H w n ev ts) := by
  unfold collect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ev _ => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

def pmTerm (P : Params) (J : ℕ) (g : ℝ) (G : Finset (MkB d J)) (A : HB d J → ℝ≥0∞) :
    Integrand d := fun w _ ev ts =>
  let ω := hc (unB G) w ev ts
  if k : Can J ω ∧ cls J ω then density P J g ω * A ⟨ω,k.1⟩ else 0

theorem pmIntegral (P : Params) (g : ℝ) (G : Finset (MkB d J)) (m : Measurable A) :
    ∫⁻ ω, A ω ∂muB P J g G = collect J (pmTerm P J g G A) := by
  let A' := Function.extend Subtype.val A (fun _ => 0)
  have me : Measurable A' := FH.PD.val_emb.measurable_extend m measurable_const
  have eq : A = fun ω => A' ω.1 := funext fun ω =>
    (Subtype.val_injective.extend_apply A (fun _ => 0) ω).symm
  conv => lhs; rw [eq]
  rw [FH.PD.muB_lint P g G me]
  refine Finset.sum_congr rfl fun w _ => tsum_congr fun n =>
    Finset.sum_congr rfl fun ev _ => lintegral_congr fun ts => ?_
  dsimp only [pmTerm]
  split_ifs with k
  · exact congrArg (_ * ·) (congrFun eq ⟨_,k.1⟩).symm
  · rfl

#print axioms pmIntegral
end FH.CY.GT

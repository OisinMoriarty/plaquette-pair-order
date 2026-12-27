/-
The torus comparison at all positive-density labels and almost all free clocks.
-/
import FH.CY_VTerm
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

open FH.RiskH.Translate
open FHG (V3 cand Q3 shV)
variable {a₀ b₀ : V3} {v : Cv8} {u r : ℝ}

variable {N : ℕ} {a : Fin N → V3} {ρ : Fin N → ℝ} {ρ₀ ρ₁ : ℝ}

open FH.RiskH.Prim
variable {Ct ct Λ : ℝ} {rk : FHG.RankRule} {hor : Bool}

local notation "𝓜" => pmC d J P hor
variable {mG : MeasurableSpace (Finset (MkB d J))} {Ki : CbB d J → HB d J → ℕ}
  {ok : Finset (RC d J) → Finset (MkB d J) → Prop}
  {agree : Finset (RC d J) → HB d J → HB d J → Prop}
  {c : Cst} {C₅ R₀ : ℝ}

variable {U : Pot (pmC d J P hor)}

variable {i : ℕ} {F : Fam (pmC d J P hor) g}

def Bound (g : ℝ) (P : Params) (f : FHG.Fld) (Φ : FHG.MPot) (d J : ℕ) [NeZero d] (G : Finset (MkB d J))
    (Γ : FHG.Graph) (A : HB d J → ℝ≥0∞) (B : FHG.THist → ℝ≥0∞) (D : ℝ) :=
  ∀ w n (ev : Fin n → EvT d) ts, Regular g G ev ts →
  ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
  let H := trial d J w Γ ts ev
  A ⟨_,k⟩ ≤ er (Real.exp D) * (total P f J (hc (unB G) w ev ts) (energy Φ H) * B H)

theorem regular_above (hp : Fits G Γ) (hd : 2 ≤ d) (hg : 0 ≤ g) (hs : |f.s| ≤ 1/2)
    (m : Measurable A) {D : ℝ} (a : Bound g P f Φ d J G Γ A B D) :
    ∫⁻ ω, A ω ∂muB P J g G ≤
      er (Real.exp (D - FHG.edgeXT Γ f.vec)) * FHG.ZT P g f Φ d J Γ B := by
  rw [pmIntegral P g G m,torIntegral,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add,sub_add_cancel,collect_mul]
  unfold collect
  refine Finset.sum_le_sum fun w _ => ENNReal.tsum_le_tsum fun n =>
    Finset.sum_le_sum fun ev _ => lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem (simp_meas n (J:ℝ)),fresh_clock G n] with ts ht hh
  dsimp only [pmTerm]
  split_ifs with u
  · rw [formula hp hd u.1 P hg hs,if_pos u.2]
    by_cases hz : density P J g (hc (unB G) w ev ts) = 0
    · rw [hz,zero_mul];exact bot_le
    exact (mul_le_mul_of_nonneg_left (a w n ev ts ⟨ht,hh,paid_pins hz⟩ u.1 u.2) (bot_le : 0 ≤ density P J g (hc (unB G) w ev ts))).trans_eq (by ac_rfl)
  · exact bot_le

theorem regular_phase (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (w : Across rk P g G Γ) (y : Cost P g f Φ G Γ A) (q : Ready d J ρ₀ ρ₁ a ρ)
    (m : ∀ i, Separated G (a i) (ρ i)) (v : Fin N → Cv8) :
    Bound g P f Φ d J G Γ (fun ω => A ω * missAll 𝓜 g a ρ G v ω)
      (flagsWeight rk P g (probes d J a ρ v)) ((heads G).card/2) := by
  intro α n ev ts ht k b
  dsimp only
  rw [← mul_assoc]
  refine mul_le_mul' (y α n ev ts ht k b) ?_
  rw [flagsWeight,probes,flags,List.map_ofFn,List.prod_ofFn]
  refine Finset.prod_le_prod' fun i _ => ?_
  exact miss_le (q.big i) (q.gap i) (accepted_meas hM G _)
    (lifts_of_walls hor (q.big i) (q.gap i) (m i)
      (w α n ev ts ht.simp k b _ _ (q.big i) (q.gap i) (m i) (v i)))

theorem regular_compare (hM : Mod6 𝓜 mG Ki ok g agree c C₅ R₀)
    (hd : 2 ≤ d) (hg : 0 ≤ g) (s : SmallField f)
    (l0 : 0 ≤ Λ) (L : Λ+1 ≤ Ct) (k : ct ≤ 1)
    (h : FHGR.U.C25 rk P (FHG.Hof g) g f Φ ρ₀ ρ₁ Λ 1 d J)
    (hf : Fits G Γ) (hj : FHGR.U.GraphOkT d J Γ) (he : Γ.E ≤ (heads G).card)
    (w : Across rk P g G Γ) (y : Cost P g f Φ G Γ A)
    (q : Ready d J ρ₀ ρ₁ a ρ) (m : ∀ i, Separated G (a i) (ρ i)) (ma : Measurable A) :
    (∫⁻ ω, A ω * ∏ i, ∫⁻ t, er ((𝓜).fail g t ω G)
       ∂(𝓜).trLaw (a i) (ρ i) ((𝓜).nT g (ρ i)) ∂muB P J g G) ≤
      FHG.Zper P g f Φ d J *
        er (Real.exp (Ct * (heads G).card - ct * ∑ i, ρ i ^ (3/2:ℝ))) := by
  refine avg_le hM a ρ G (q.law P hor) ma fun v => ?_
  have a' := regular_phase hM w y q m v
  have p := regular_above hf hd hg s.1 (ma.mul (missAll_meas hM a ρ G (q.law P hor) v)) a'
  have u := h Γ _ hj (q.flags v)
  rw [charges] at u
  exact spend_mul p u (spend hj s he l0 L k ρ fun i => by linarith [q.big i])

#print axioms regular_compare
end FH.CY.GT

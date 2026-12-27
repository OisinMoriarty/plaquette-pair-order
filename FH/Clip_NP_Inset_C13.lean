/-
All-stage C.13 and the actual C.10 input on the simple history subtype
from the original LC2 and the original marked tests at simple exterior
records. No all-history bound on the torus potential is used.
-/
import FH.Clip_NP_Inset_Inc
import FH.Plus_Induction
import FH.Clip_NP_General_Checks
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}

open FH.RiskH.Bridge FH.HI

theorem ordinary (hv : s.Valid) (prev : ∀ j < k, General.Good s j)
    {Q : Box} (hcube : Q.IsCube) (h : FHG.Rj s.F s.q k ≤ Q.s) (ω : History) :
    FHG.PhiOnM ((FH.P.modelP s.D (FH.R6.prefB s.D s.b s.cst)).pref
      s.F s.q s.μ k FHG.Fld.zero s.g) Q .open_ [] ω ≤ Q.s ^ 3 / 2 := by
  rw [FH.P.modelP_pref hv.hsub]
  exact open_small (Φ:=s.Φ) hv.hc hv.h1 hv.ho (fun _ _ => FH.R6.prefB_zero ..)
    (fun _ => FH.R6.prefB_empty ..) (inc hv prev) hcube (hv.volume Q h) ω

theorem torus_lower_bound (hv : s.Valid) (prev : ∀ j < k, General.Good s j)
    (hp : s.Period k d J) (hor : Bool) (V : CbB d J) (h : FHG.Rj s.F s.q k ≤ V.1.s)
    (ω : chosen s.g d J) :
    -(V.1.s ^ 3 / 2) ≤ ((s.S d J hor k).1.on (cls' V.1) 0 ω.1 ∅).re := by
  have pr := prior hv hp hor false prev
  have md := (hv.base k d J hor hp).1
  have hs := hv.volume V.1 h
  obtain ⟨a,ha⟩ := cls_in_ball (d:=d) (J:=J) V.2.1 hs
  have hc : ((cls' (d:=d) (J:=J) V.1).card : ℝ) ≤ s.c.Cv * V.1.s ^ 3 :=
    (Nat.cast_le.mpr (Finset.card_le_card ha)).trans (md.geo.ball_card a _ (by linarith))
  exact torus_lower (c:=thin s.c (s.A+1)) (thin_ok hv.hc hv.hA)
    hv.h1 pr.c17 pr.pot (cls' V.1) (s:=V.1.s) (by linarith) hc hv.ht ω


theorem subtype_total {α : Type} [MeasurableSpace α] {Y : Set α} {μ : Measure α}
    (m : MeasurableSet Y) (h : ∀ᵐ x ∂μ, x ∈ Y) :
    μ Set.univ = (μ.comap (Subtype.val : Y → α)) Set.univ := by
  have l := map_val m h
  have v := congrArg (fun ν : Measure α => ν Set.univ) l
  dsimp only at v
  rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,Set.preimage_univ] at v
  exact v.symm

theorem mass {hor : Bool} {P : Params} {g : ℝ} {V : CbB d J} {e : ExB d J}
    (h : Realized (model g d J P hor) V e) :
    Realized (pmC d J P hor) V e ∧
    kerC P g V.1 ∅ e Set.univ = (model g d J P hor).ker g V ∅ e Set.univ := by
  obtain ⟨ω,G,rfl⟩ := h
  have t := cover g d J P hor
  exact ⟨⟨ω.1,G,rfl⟩,subtype_total t.ms (t.ker_ae (t.take V ω.1 G ω.2) V ∅)⟩

theorem lower (hv : s.Valid) (prev : ∀ j < k, General.Good s j) (lc : s.LC k)
    (hp : s.Period k d J) (hor : Bool) :
    C13At s.g (s.R k) (s.A+1) (pot (chosen s.g d J) (s.S d J hor k).1) := by
  rw [hv.he k]
  intro V e hlo hhi ha _
  change CbB d J at V
  change ExB d J at e
  change adC s.P s.g V.1 e at ha
  refine ⟨adm_net ha,fun hr => ?_⟩
  obtain ⟨hr',he⟩ := mass (g:=s.g) (P:=s.P) (hor:=hor) hr
  have h₁ := (lc V.1 (rcB V.1 e) .open_ V.2.1 hlo hhi ha.2.2 (rcB_half V.1 e) trivial).2
  have h₂ := pay_open s.P s.g V.1 (rcB V.1 e) (ordinary hv prev V.2.1 hlo)
  rw [unmarked_mass (V:=V) (hor:=hor) ha hr',he] at h₂
  apply restore_net ha hv.hg
  change er (Real.exp (-((s.A + 1) * V.1.s ^ 3))) * _ ≤ _
  rw [pay_prices]
  exact le_trans (mul_le_mul_of_nonneg_left
    (le_trans (mul_le_mul_of_nonneg_left h₁ (zero_le _)) h₂) (zero_le _))
    (pay_torus (M:=model s.g d J s.P hor) (X:=cls' (d:=d) (J:=J) V.1) (C:=V.1.s^3/2)
      (pot (chosen s.g d J) (s.S d J hor k).1) _ (torus_lower_bound hv prev hp hor V hlo))

theorem complete (hv : s.Valid) (lc : ∀ i ≤ k, s.LC i)
    (test : ∀ i ≤ k, General.Test s i) : General.Good s k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have prev : ∀ i < k, General.Good s i := fun i hi =>
      ih i hi (fun j hj => lc j (by omega)) (fun j hj => test j (by omega))
    intro d J _ _ hor hp
    exact ⟨(cover s.g d J s.P hor).c12.mpr (test k le_rfl _ _ hor hp),
      lower hv prev (lc k le_rfl) hp hor⟩

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.complete

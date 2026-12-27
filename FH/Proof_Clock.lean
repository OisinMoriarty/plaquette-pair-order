/-
Opening the period at the lower time face, including boxes meeting or crossing the seam.
-/
import FH.R6_KerM
import FH.DT_Rot
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

open FH.HX.Sh
def liftClock (Q : Box) (J : ℕ) (t : ℝ) : ℝ :=
  FH.DT.rr J (md J Q.t0) t + (Q.t0 - md J Q.t0)
def locClock (Q : Box) (J : ℕ) (t : ℝ) : ℝ :=
  Q.t0 + Q.len / 2 + cdf J (t - (Q.t0 + Q.len / 2))

theorem clock_meas (Q : Box) (J : ℕ) : Measurable (liftClock Q J) :=
  (FH.DT.rr_meas J _).add_const _

theorem clock_mod (Q : Box) (t : ℝ) : ∃ k : ℤ, liftClock Q J t = t + J * k := by
  obtain ⟨k,hk⟩ := md_ex (J := J) Q.t0
  unfold liftClock FH.DT.rr
  split_ifs
  · refine ⟨-k,?_⟩
    push_cast
    linarith
  · refine ⟨1-k,?_⟩
    push_cast
    linarith

theorem clock_bounds (Q : Box) {t : ℝ} (ht : t ∈ Set.Ioo 0 (J : ℝ)) :
    Q.t0 < liftClock Q J t ∧ liftClock Q J t ≤ Q.t0 + J := by
  have hm := md_pos (J:=J) Q.t0
  unfold liftClock FH.DT.rr
  split_ifs <;> constructor <;> linarith [ht.1,ht.2,hm.1,hm.2]

theorem period_unique {x u v : ℝ} {i j : ℤ}
    (hu : u = x + J * i) (hv : v = x + J * j)
    (lo : u - v < J) (hi : v - u < J) : u = v := by
  have hj : (0:ℝ) < J := dpos
  rcases lt_trichotomy i j with h|rfl|h
  · have t : (i:ℝ) + 1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [mul_le_mul_of_nonneg_left t hj.le]
  · exact hu.trans hv.symm
  · have t : (j:ℝ) + 1 ≤ i := by exact_mod_cast Int.add_one_le_of_lt h
    linarith [mul_le_mul_of_nonneg_left t hj.le]

theorem clock_inj (Q : Box) : Set.InjOn (liftClock Q J) (Set.Ioo 0 J) := by
  intro t ht u hu he
  obtain ⟨i,hi⟩ := clock_mod (J:=J) Q t
  obtain ⟨j,hj⟩ := clock_mod (J:=J) Q u
  refine period_unique (J:=J) (x:=liftClock Q J t) (i:=-i) (j:=-j) ?_ ?_ ?_ ?_
  all_goals push_cast; linarith [ht.1,ht.2,hu.1,hu.2]

omit [NeZero J] in
theorem loc_mem {t : ℝ} (hin : inT Q J t) : locClock Q J t ∈ Set.Ioo Q.t0 Q.t1 := by
  have h := abs_lt.mp hin
  unfold locClock Box.t1
  constructor <;> linarith [h.1,h.2]

theorem clock_eq (hl : Q.len < J) {t : ℝ} (ht : t ∈ Set.Ioo 0 (J : ℝ))
    (hin : inT Q J t) : liftClock Q J t = locClock Q J t := by
  obtain ⟨i,hi⟩ := clock_mod (J:=J) Q t
  have hc := clock_bounds Q ht
  have hv := loc_mem hin
  change _ < _ ∧ _ < Q.t0 + Q.len at hv
  refine period_unique (J:=J) hi (j:=-round ((t - (Q.t0 + Q.len / 2)) / J)) ?_ ?_ ?_
  · unfold locClock cdf
    push_cast
    ring
  · linarith [hc.1,hc.2,hv.1,hv.2]
  · linarith [hc.1,hc.2,hv.1,hv.2]

theorem clock_iff (hl : Q.len < J) {t : ℝ} (ht : t ∈ Set.Ioo 0 (J : ℝ)) :
    inT Q J t ↔ liftClock Q J t ∈ Set.Ioo Q.t0 Q.t1 := by
  constructor
  · intro h
    rw [clock_eq hl ht h]
    exact loc_mem h
  · obtain ⟨k,hk⟩ := clock_mod (J:=J) Q t
    rw [inT_ex,hk]
    exact fun h => ⟨k,h⟩

theorem clock_mp (Q : Box) : MeasurePreserving (liftClock Q J)
    (volume.restrict (Set.Ioo 0 (J:ℝ))) (volume.restrict (Set.Ioo Q.t0 (Q.t0 + J))) := by
  have h := md_pos (J:=J) Q.t0
  have m : MeasurePreserving (fun t => t + (Q.t0 - md J Q.t0))
      (volume.restrict (Set.Ioo (md J Q.t0) (md J Q.t0 + J)))
      (volume.restrict (Set.Ioo Q.t0 (Q.t0 + J))) := by
    have mf : Measurable (fun t => t + (Q.t0 - md J Q.t0)) := measurable_id.add_const _
    refine ⟨mf,Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply mf hs,Measure.restrict_apply (mf hs),Measure.restrict_apply hs]
    have h1 : ((fun t => t + (Q.t0 - md J Q.t0)) ⁻¹' s ∩ Set.Ioo (md J Q.t0) (md J Q.t0 + J)) =
        (fun t => t + (Q.t0 - md J Q.t0)) ⁻¹' (s ∩ Set.Ioo Q.t0 (Q.t0 + J)) := by
      ext t
      simp only [Set.mem_inter_iff,Set.mem_preimage,Set.mem_Ioo]
      exact and_congr_right fun _ => by constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    rw [h1,measure_preimage_add_right]
  exact m.comp (FH.DT.rr_mp h.1 h.2)

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.clock_eq
#print axioms FH.RiskH.Bridge.clock_mp

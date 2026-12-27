/-
Exact change of variables from ordinary simplex times to the ordered local interval of kerC.
No assumption that the box misses the time seam. No loss from sorting free labels.
-/
import FH.Proof_Clock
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
variable {E : Type} [Countable E] {n : ℕ}

theorem clock_pi_mp (Q : Box) (n : ℕ) :
    MeasurePreserving (fun ts : Fin n → ℝ => liftClock Q J ∘ ts)
      (volume.restrict (Cb 0 J (Fin n))) (volume.restrict (Cb Q.t0 (Q.t0 + J) (Fin n))) := by
  rw [FH.DT.cb_pi,FH.DT.cb_pi]
  exact measurePreserving_pi _ _ fun _ : Fin n => clock_mp Q

open Classical in
def rotateCut (Q : Box) (J : ℕ) (U : Multiset (ℝ × E) → ℝ≥0∞) (M : Multiset (ℝ × E)) :=
  if ∀ z ∈ M, inT Q J z.1 then U (M.map fun z => (liftClock Q J z.1,z.2)) else 0

theorem rotate_ms (Q : Box) (J : ℕ) (U : Multiset (ℝ × E) → ℝ≥0∞)
    (ts : Fin n → ℝ) (ev : Fin n → E) :
    rotateCut Q J U (ms ts ev) =
    ({t | ∀ i, inT Q J (t i)} : Set (Fin n → ℝ)).indicator
      (fun t => U (ms (liftClock Q J ∘ t) ev)) ts := by
  classical
  have h : (∀ z ∈ ms ts ev, inT Q J z.1) ↔ ∀ i, inT Q J (ts i) :=
    ms_forall (p:=fun t _ => inT Q J t)
  unfold rotateCut Set.indicator
  simp only [h,Set.mem_setOf_eq]
  unfold ms
  rw [Multiset.map_map]
  rfl

theorem rotate_domain (Q : Box) (J n : ℕ) [NeZero J] :
    MeasurableSet ({t | ∀ i, inT Q J (t i)} : Set (Fin n → ℝ)) :=
  mall fun i => by
    have mi : Measurable fun t : Fin n → ℝ => t i := measurable_pi_apply i
    exact mi (inT_meas (J := J) Q)

theorem rotate_meas (Q : Box) (J : ℕ) [NeZero J] {U : Multiset (ℝ × E) → ℝ≥0∞}
    (h : ∀ n (ev : Fin n → E), Measurable fun ts : Fin n → ℝ => U (ms ts ev)) :
    ∀ n (ev : Fin n → E), Measurable fun ts : Fin n → ℝ => rotateCut Q J U (ms ts ev) := by
  intro n ev
  simp only [rotate_ms]
  exact ((h n ev).comp (measurable_pi_lambda _ fun i =>
    (clock_meas Q J).comp (measurable_pi_apply i))).indicator (rotate_domain Q J n)

theorem rotate_pi (hl : Q.len < J) {U : Multiset (ℝ × E) → ℝ≥0∞}
    (h : ∀ n (ev : Fin n → E), Measurable fun ts : Fin n → ℝ => U (ms ts ev))
    (ev : Fin n → E) :
    (∫⁻ ts in Cb 0 J (Fin n), rotateCut Q J U (ms ts ev)) =
      ∫⁻ ts in Cb Q.t0 Q.t1 (Fin n), U (ms ts ev) := by
  have sub : Cb Q.t0 Q.t1 (Fin n) ⊆ Cb Q.t0 (Q.t0 + J) (Fin n) := by
    intro ts h i
    exact ⟨(h i).1,(h i).2.trans (add_lt_add_left hl _)⟩
  have h1 := (clock_pi_mp (J:=J) Q n).lintegral_comp ((h n ev).indicator (Cb_meas Q.t0 Q.t1 _))
  rw [lintegral_indicator (Cb_meas Q.t0 Q.t1 _),Measure.restrict_restrict
    (Cb_meas Q.t0 Q.t1 _),Set.inter_eq_self_of_subset_left sub] at h1
  refine Eq.trans ?_ h1
  refine setLIntegral_congr_fun (Cb_meas _ _ _) fun ts ht => ?_
  have iff : (∀ i, inT Q J (ts i)) ↔ liftClock Q J ∘ ts ∈ Cb Q.t0 Q.t1 (Fin n) :=
    forall_congr' fun i => clock_iff hl (ht i)
  rw [rotate_ms]
  by_cases b : ts ∈ {t : Fin n → ℝ | ∀ i, inT Q J (t i)}
  · rw [Set.indicator_of_mem b, Set.indicator_of_mem (iff.mp b)]
  · rw [Set.indicator_of_notMem b,Set.indicator_of_notMem (mt iff.mpr b)]

theorem rotate_ord (hl : Q.len < J)
    (W : ∀ n, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞)
    (hW : ∀ n ev, Measurable fun ts => W n ts ev) (n : ℕ) :
    (∑' ev : Fin n → E, ∫⁻ ts in Ti Q J n, up W (ms (liftClock Q J ∘ ts) ev)) =
      ∑' ev : Fin n → E, ∫⁻ ts in simplex Q n, W n ts ev := by
  have h := up_meas W hW
  have e0 := ord (rotateCut Q J (up W)) (rotate_meas Q J h) 0 J n
  have e1 := ord (up W) h Q.t0 Q.t1 n
  have ef : (n.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have he : (∑' ev : Fin n → E, ∫⁻ ts in Sx 0 J n, rotateCut Q J (up W) (ms ts ev)) =
      ∑' ev : Fin n → E, ∫⁻ ts in Sx Q.t0 Q.t1 n, up W (ms ts ev) := by
    apply ENNReal.mul_right_inj ef (ENNReal.natCast_ne_top _) |>.mp
    rw [← e0,← e1]
    exact tsum_congr fun ev => rotate_pi hl h ev
  refine Eq.trans ?_ (he.trans ?_)
  · refine tsum_congr fun ev => ?_
    simp only [rotate_ms]
    rw [lintegral_indicator (rotate_domain Q J n),Measure.restrict_restrict (rotate_domain Q J n)]
    have hd : {t : Fin n → ℝ | ∀ i, inT Q J (t i)} ∩ Sx 0 J n = Ti Q J n := by
      ext t
      simp only [Sx,Ti,AR.Simp,Set.mem_inter_iff,Set.mem_setOf_eq]
      tauto
    rw [hd]
  · refine tsum_congr fun ev => ?_
    exact setLIntegral_congr_fun (Sx_meas Q.t0 Q.t1 _) fun ts hts => up_eq W ev hts.1

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.rotate_ord

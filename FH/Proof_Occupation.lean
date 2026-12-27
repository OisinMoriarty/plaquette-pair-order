/-
Full word and occupation recovery. The slope term in the kernel is transported
by the volume-preserving opening of the time arc, without a sign or size condition.
-/
import FH.Proof_Match
import FH.HX_WV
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

variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)

open FH.R6.CN (Realized)
open FH.HX.Cu (word_meas cnt_int occ_set)

theorem raw_prefix (h : adC P g V.1 e) (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (hv : valid V.1 (rcB V.1 e) (chron (raw V e ev ts σ))) (r : ℝ) (x : Site) :
    some (wordAt (rcB V.1 e).wlo (chron (raw V e ev ts σ)) r x) =
      chain (before r (TV (chron (raw V e ev ts σ)) x)) ((rcB V.1 e).wlo x) := by
  obtain ⟨v,hv,_⟩ := hv
  have ho : ∀ x, FH.R4.One (chron (raw V e ev ts σ)) x :=
    fun x A hA => raw_one V e ev ts σ x A ((FH.R4.chron_perm _).mem_iff.mp hA)
  have hd : ∀ x, FH.R4.Dst (chron (raw V e ev ts σ)) x :=
    fun _ => ((FH.R4.chron_perm _).symm.pairwise (raw_ne h ht hf ev σ) fun h' => h'.symm).imp
      fun h' _ _ => h'
  have he x := FH.R4.TV_chron (ho x) (hd x) (raw_srt h ht hf ev σ x)
  have hh := FH.R4.wordAt_site (w:=(rcB V.1 e).wlo) ho hd
    (fun x => ⟨v x,by rw [he x]; exact (FH.R4.run_iff _ _ _).mp hv x⟩) r x
  rw [he x] at hh
  exact hh

theorem read_word (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hx : x ∈ V.1.sites)
    (hK : Kin V.1 J e.1 e.2.1 (joined V e ev w ts)) (σ : Equiv.Perm (Fin n))
    {t : ℝ} (h0 : 0 < t) (h1 : t < J) (hi : inT V.1 J t) :
    wordAt (rcB V.1 e).wlo (chron (raw V e ev ts σ)) (liftClock V.1 J t) x =
      vl (joined V e ev w ts) (tp d x) t := by
  have hv := ((glued_iff h hr ht hf ev w σ).mp hK).1
  obtain ⟨ha,hv',_,hcl⟩ := kin_match.mp hK x hx
  apply Option.some.inj
  rw [raw_prefix h ht hf hv,lo e hx]
  exact one_prefix (joined_can h.1 ht hf ev w) (site_period h ht hf hx ev w σ)
    (cb_len V) ha hv' hcl h0 h1 hi

open Classical in
theorem cut_integral (hl : Q.len < J) {f : ℝ → ℝ} (hm : Measurable f) :
    (∫ t in Set.Ioo Q.t0 Q.t1, f t) =
      ∫ t in (0:ℝ)..J, if inT Q J t then f (liftClock Q J t) else 0 := by
  have sub : Set.Ioo Q.t0 Q.t1 ⊆ Set.Ioo Q.t0 (Q.t0 + J) :=
    Set.Ioo_subset_Ioo le_rfl (add_le_add_left hl.le _)
  have he : (∫ t in Set.Ioo Q.t0 (Q.t0 + J), (Set.Ioo Q.t0 Q.t1).indicator f t) =
      ∫ t in Set.Ioo Q.t0 Q.t1, f t := by
    rw [setIntegral_indicator measurableSet_Ioo,Set.inter_eq_self_of_subset_right sub]
  have hh := (clock_mp (J:=J) Q).map_eq
  refine Eq.trans he.symm ?_
  rw [← hh,integral_map (clock_meas Q J).aemeasurable
    (hm.indicator measurableSet_Ioo).aestronglyMeasurable,
    intervalIntegral.integral_of_le (Nat.cast_nonneg J),integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  by_cases hi : inT Q J t
  · exact (Set.indicator_of_mem ((clock_iff hl ht).mp hi) f).trans (if_pos hi).symm
  · exact (Set.indicator_of_notMem (mt (clock_iff hl ht).mpr hi) f).trans (if_neg hi).symm

theorem occ_sites (Q : Box) (w : Word) (L : List Timed) : occupation Q w L =
    ∑ x ∈ Q.sites, ∫ t in Set.Ioo Q.t0 Q.t1, ((wordAt w L t x).n : ℝ) := by
  have h (x : Site) := cnt_int w L {x} Q.t0 Q.t1
  rw [occ_set,← integral_finset_sum _ fun x _ => by simpa [count] using h x]
  simp [count]

omit [NeZero J] in
open Classical in
theorem tor_sites (V : CbB d J) (ω : Hs d) :
    (ocR J ω fun x t => inS V.1 x ∧ inT V.1 J t) =
    ∑ x ∈ V.1.sites, ∫ t in (0:ℝ)..J, if inT V.1 J t then ((vl ω (tp d x) t).n : ℝ) else 0 := by
  let f (z : Pl d) := ∫ t in (0:ℝ)..J, if inT V.1 J t then ((vl ω z t).n : ℝ) else 0
  have h : (∑ x ∈ V.1.sites, f (tp d x)) = ∑ z ∈ bs V.1 d, f z := by
    refine Finset.sum_nbij (tp d) (fun _ hx => mem_bs.mpr (plain_in hx))
      (tp_injOn V.1 (width V).1.le (width V).2.1.le) (fun z hz => ?_) (fun _ _ => rfl)
    obtain ⟨x,hx,he⟩ := (inS_iff V.1 z).mp (mem_bs.mp hz)
    exact ⟨x,hx,he⟩
  refine Eq.trans ?_ h.symm
  unfold ocR bs
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : inS V.1 z <;> simp [hz,f]

theorem occupation_eq (h : adC P g V.1 e) (hr : Realized (pmC d J P hor) V e)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts)
    (hK : Kin V.1 J e.1 e.2.1 (joined V e ev w ts)) (σ : Equiv.Perm (Fin n)) :
    occupation V.1 (rcB V.1 e).wlo (chron (raw V e ev ts σ)) =
      ocR J (joined V e ev w ts) fun x t => inS V.1 x ∧ inT V.1 J t := by
  classical
  rw [occ_sites,tor_sites]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hm : Measurable fun t => ((wordAt (rcB V.1 e).wlo (chron (raw V e ev ts σ)) t x).n : ℝ) := by
    simpa [count] using word_meas (rcB V.1 e).wlo (chron (raw V e ev ts σ)) {x}
  rw [cut_integral (cb_len V) hm]
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg J),intervalIntegral.integral_of_le
    (Nat.cast_nonneg J),integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht' => ?_
  by_cases hi : inT V.1 J t
  · simp only [if_pos hi,read_word h hr ht hf hx hK σ ht'.1 ht'.2 hi]
  · simp only [if_neg hi]

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.occupation_eq

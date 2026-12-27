/-
For the upper bound each contributing filling is valid and has precisely the
required seam letters. This implication needs no support hypothesis on e.
-/
import FH.Cut_Site
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)

variable {U : List Timed}

def seamLetters (V : CbB d J) (e : ExB d J) (L : List Timed) : SeamW V.1 J d :=
  ⟨fun z => if seam V.1 J z then seed V.1 J (TV L (representative V.1 z)) (e.1 z) else .e,
    fun _ h => if_neg h⟩

theorem good (h : adC P g V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) (σ : Equiv.Perm (Fin n)) :
    valid V.1 (rcB V.1 e) (chron (rawM V e U ev ts σ)) ∧
    w = seamLetters V e (chron (rawM V e U ev ts σ)) := by
  have hs x (hx : x ∈ V.1.sites) := by
    have hp := period h hG hU ht hf hc hx σ
    obtain ⟨ha,ha'⟩ := kin_match.mp hk x hx
    exact (one_site hc hp (cb_len V) ha _).mpr ha'
  constructor
  · refine ⟨(rcB V.1 e).whi,(FH.R4.run_iff _ _ _).mpr (fun x => ?_),fun _ _ => rfl⟩
    by_cases hx : x ∈ V.1.sites
    · rw [lo e hx,hi e hx]
      exact (hs x hx).1
    · rw [rawM_off h.1 hG hU hx]
      simp [rcB,recT,hx,chain]
  · apply Subtype.ext
    funext z
    by_cases hz : seam V.1 J z
    · obtain ⟨x,hx,rfl⟩ := (inS_iff V.1 z).mp hz.1
      simp only [seamLetters,if_pos hz,rep_tp hx]
      have he : (filled V G e ev w ts).1.2.1 (tp d x) = w.1 (tp d x) := if_pos hz
      exact he.symm.trans ((hs x hx).2 hz.2)
    · exact (w.2 z hz).trans ((seamLetters V e _).2 z hz).symm

theorem readPrefix (h : adC P g V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hv : valid V.1 (rcB V.1 e) (chron (rawM V e U ev ts σ))) (r : ℝ) (x : Site) :
    some (wordAt (rcB V.1 e).wlo (chron (rawM V e U ev ts σ)) r x) =
      chain (before r (TV (chron (rawM V e U ev ts σ)) x)) ((rcB V.1 e).wlo x) := by
  obtain ⟨v,hv,_⟩ := hv
  have ho : ∀ x, FH.R4.One (chron (rawM V e U ev ts σ)) x :=
    fun x A hA => rawM_one hU e ev ts σ x A ((FH.R4.chron_perm _).mem_iff.mp hA)
  have hd : ∀ x, FH.R4.Dst (chron (rawM V e U ev ts σ)) x :=
    fun x => ((FH.R4.chron_perm _).pairwise_iff (sep_symm x)).mpr
      (rawM_dst h hG hU ht hf hc σ x)
  have he x := FH.R4.TV_chron (ho x) (hd x) (rawM_srt h hG hU ht hf hc σ x)
  have hh := FH.R4.wordAt_site (w:=(rcB V.1 e).wlo) ho hd
    (fun x => ⟨v x,by rw [he x]; exact (FH.R4.run_iff _ _ _).mp hv x⟩) r x
  rw [he x] at hh
  exact hh

theorem word (h : adC P g V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hx : x ∈ V.1.sites) (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts))
    (σ : Equiv.Perm (Fin n)) {t : ℝ} (h0 : 0 < t) (h1 : t < J) (hi : inT V.1 J t) :
    wordAt (rcB V.1 e).wlo (chron (rawM V e U ev ts σ)) (liftClock V.1 J t) x =
      vl (filled V G e ev w ts) (tp d x) t := by
  have hv := (good h hG hU ht hf hc hk σ).1
  obtain ⟨ha,hv',_,hcl⟩ := kin_match.mp hk x hx
  apply Option.some.inj
  rw [readPrefix h hG hU ht hf hc hv,lo e hx]
  exact one_prefix hc (period h hG hU ht hf hc hx σ) (cb_len V) ha hv' hcl h0 h1 hi

open FH.HX.Cu (word_meas)
theorem occupation_eq (h : adC P g V.1 e) (hG : Interior V.1 G) (hU : Units V.1 G U)
    (ht : ts ∈ Ti V.1 J n) (hf : Fresh e ts) (hc : Can J (filled V G e ev w ts))
    (hk : Kin V.1 J e.1 e.2.1 (filled V G e ev w ts)) (σ : Equiv.Perm (Fin n)) :
    occupation V.1 (rcB V.1 e).wlo (chron (rawM V e U ev ts σ)) =
      ocR J (filled V G e ev w ts) fun x t => inS V.1 x ∧ inT V.1 J t := by
  rw [occ_sites,tor_sites]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hm : Measurable fun t => ((wordAt (rcB V.1 e).wlo (chron (rawM V e U ev ts σ)) t x).n : ℝ) := by
    simpa [count] using word_meas (rcB V.1 e).wlo (chron (rawM V e U ev ts σ)) {x}
  rw [cut_integral (cb_len V) hm]
  rw [intervalIntegral.integral_of_le (Nat.cast_nonneg J),intervalIntegral.integral_of_le
    (Nat.cast_nonneg J),integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht' => ?_
  by_cases hi : inT V.1 J t
  · simp only [if_pos hi,word h hG hU ht hf hc hx hk σ ht'.1 ht'.2 hi]
  · simp only [if_neg hi]

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.good
#print axioms FH.RiskH.Marked.occupation_eq


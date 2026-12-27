/-
Failure of separation from the time planes has small placement measure, even for a fixed list of moves.
-/
import FH.DT_Sweep
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

open Classical
variable {m : ℕ} {P : Params}
def windows (m j k : ℕ) (q s : ℝ) : Set ℝ :=
  Set.Ioo (s - (m:ℝ)*k/2^j - q) (s - (m:ℝ)*k/2^j + q) ∪
  Set.Ioo (s + m - (m:ℝ)*k/2^j - q) (s + m - (m:ℝ)*k/2^j + q)
def nearPlane (m j : ℕ) (q : ℝ) (l : List TE) : Set ℝ :=
  ⋃ e ∈ l.toFinset, ⋃ k ∈ Finset.range (2^j+1), windows m j k q e.1

theorem liftR_cases {t s : ℝ} (t0 : 0 ≤ t) (t1 : t < m) (s0 : 0 < s) (s1 : s < m) :
    liftR m t s = s ∨ liftR m t s = s+m := by
  have d0 : (0 : ℝ) < m := by linarith
  have a := Int.floor_le ((s-t)/m)
  have b := Int.lt_floor_add_one ((s-t)/m)
  rw [le_div_iff₀ d0] at a
  rw [div_lt_iff₀ d0] at b
  have p : ((⌊(s-t)/m⌋ : ℤ) : ℝ) < 1 := by
    exact lt_of_mul_lt_mul_right (by linarith) d0.le
  have q : (-2:ℝ) < ((⌊(s-t)/m⌋ : ℤ) : ℝ) := by
    exact lt_of_mul_lt_mul_right (by linarith) d0.le
  have p' : ⌊(s-t)/m⌋ < 1 := by exact_mod_cast p
  have q' : (-2:ℤ) < ⌊(s-t)/m⌋ := by exact_mod_cast q
  have r : ⌊(s-t)/m⌋ = 0 ∨ ⌊(s-t)/m⌋ = -1 := by omega
  rcases r with h|h <;> simp [liftR,h]

theorem bad_in_windows {hm : 0 < m} {p : Site} {t : ℝ} (t0 : 0 ≤ t) (t1 : t < m)
    {h : THist} (reg : RegT m (0,0) h) (bad : ¬ PlaneOK P m hm (p,t) h) :
    t ∈ nearPlane m (lastLevel P.B m) (qpr P m) h.2 := by
  unfold PlaneOK at bad
  push_neg at bad
  obtain ⟨b,hb,k,hk,near⟩ := bad
  obtain ⟨l,h1,h2⟩ := List.mem_flatten.1 hb
  obtain ⟨⟨s,e⟩,he,H⟩ := List.mem_map.1 h1
  subst l
  have ne := crs_iff.1 (List.ne_nil_of_mem h2)
  rw [cutActs_mk (reg.mv _ he) ne (s := 0) (κ := 0)] at h2
  have be : b.t = liftR m t s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h2
    rcases h2 with rfl|rfl <;> rfl
  refine Set.mem_iUnion₂.2 ⟨(s,e),List.mem_toFinset.2 he,
    Set.mem_iUnion₂.2 ⟨k,Finset.mem_range.2 (Nat.lt_succ_of_le hk),?_⟩⟩
  change |b.t - (t + (m:ℝ)*k/2^lastLevel P.B m)| < _ at near
  rw [be,abs_lt] at near
  obtain ⟨s0,s1⟩ := reg.rng _ he
  rcases liftR_cases t0 t1 s0 s1 with g|g
  · left; exact ⟨by dsimp only; linarith,by dsimp only; linarith⟩
  · right; exact ⟨by dsimp only; linarith,by dsimp only; linarith⟩


theorem window_vol {q : ℝ} (hq : 0 < q) (m j k : ℕ) (s : ℝ) :
    volume (windows m j k q s) ≤ er (4*q) := by
  unfold windows
  refine (measure_union_le _ _).trans ?_
  rw [Real.volume_Ioo,Real.volume_Ioo,← ENNReal.ofReal_add (by linarith) (by linarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

theorem near_meas (m j : ℕ) (q : ℝ) (l : List TE) : MeasurableSet (nearPlane m j q l) := by
  unfold nearPlane
  exact .biUnion l.toFinset.countable_toSet fun e _ =>
    .biUnion (Finset.range _).countable_toSet fun k _ => measurableSet_Ioo.union measurableSet_Ioo

theorem near_vol {q : ℝ} (hq : 0 < q) (hm : 0 < m) (B : ℕ) (l : List TE) :
    volume (nearPlane m (lastLevel B m) q l) ≤ er (8*q) * er (l.length : ℝ) * er (m : ℝ) := by
  have d1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have s : (2 : ℝ)^lastLevel B m + 1 ≤ 2 * m := by linarith [last_pow d1 B]
  have t : (l.toFinset.card : ℝ) ≤ l.length := by exact_mod_cast l.toFinset_card_le
  unfold nearPlane
  refine (measure_biUnion_finset_le _ _).trans ?_
  have h : ∀ e : TE, volume (⋃ k ∈ Finset.range (2^lastLevel B m + 1),
      windows m (lastLevel B m) k q e.1) ≤
      er ((2 : ℝ)^lastLevel B m + 1) * er (4*q) := by
    intro e
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ => window_vol hq m _ k e.1).trans ?_)
    rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    push_cast
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_pow (by positivity)]
    norm_num
  refine (Finset.sum_le_sum fun e _ => h e).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc
    _ ≤ (l.length : ℝ) * ((2*m) * (4*q)) := by gcongr
    _ = _ := by ring

theorem plane_place (hd : b₀ ∣ m) (hm : 0 < m) (P : Params) (o : Site) (h : THist) (reg : RegT m (0,0) h) :
    place m o (miss (PlaneOK P m hm)) h ≤ er (8*qpr P m) * numX h := by
  let F := nearPlane m (lastLevel P.B m) (qpr P m) h.2
  have q0 : 0 < qpr P m := Real.exp_pos _
  rw [← pl_const hd hm (er (8*qpr P m) * numX h)]
  unfold place meanPl
  refine ENNReal.div_le_div_right (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) _
  dsimp only
  rw [setLIntegral_const, Real.volume_Ico,sub_zero]
  refine le_trans (lintegral_mono_ae (g := F.indicator (fun _ => (1:ℝ≥0∞))) ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
    unfold miss FH.ind
    split
    next bad =>
      rw [Set.indicator_of_mem (show t ∈ F from bad_in_windows ht.1 ht.2 reg bad)]
    · exact zero_le _
  · refine (setLIntegral_le_lintegral _ _).trans ?_
    rw [lintegral_indicator (near_meas ..),setLIntegral_const,one_mul]
    exact near_vol q0 hm _ _

theorem plane_est {Φ : ℕ → History → ℝ} {w : V3_D} {A' C η : ℝ} {o : Site}
    {hm : 0 < m} (hd : b₀ ∣ m) (ms : MeasT Φ m)
    (mo : Moments P Φ m hm w o A' C)
    (h : 8*qpr P m*(C*(m : ℝ)^3) ≤ η) :
    mix P Φ m w o (miss (PlaneOK P m hm)) ≤ er η * Zper P Φ m w := by
  have q0 : 0 < qpr P m := Real.exp_pos _
  exact (mix_bound hd hm ms jm_plane (plane_place hd hm P o)).trans (er_smul (by positivity) mo.len h)

end FH.DT
#print axioms FH.DT.plane_est


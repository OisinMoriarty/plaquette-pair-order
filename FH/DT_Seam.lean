/-
Remaining cut tests as measurable indicators. No bounds on their probabilities are assumed here.
-/
import FH.DT_Markov
import FH.DT_Trial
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
def CountOK (P : Params) (m : ℕ) (y : Site × ℝ) (h : THist) : Prop :=
  ((cutRec m y h).acts.length : ℝ) ≤ (m : ℝ)^(2+3*P.σ)
def PlaneOK (P : Params) (m : ℕ) (hm : 0 < m) (y : Site × ℝ) (h : THist) : Prop :=
  ∀ b ∈ (cutRec m y h).acts, ∀ k ≤ 2 ^ lastLevel P.B m,
    qpr P m ≤ |b.t - tplane (cutBox m hm y) (lastLevel P.B m) k|
def SevenOK (P : Params) (m : ℕ) (hm : 0 < m) (a : ℝ) (y : Site × ℝ) (h : THist) : Prop :=
  let Q := cutBox m hm y
  let lam := cutRec m y h
  ∑ U ∈ (allTiles P.B Q).filter (fun U => U.width Q ≤ 3*(m : ℝ)^(1-14*P.σ)),
    U.width Q * max 0 (KP Q lam U - P.C₀ * Q.s ^ (2*P.σ) * U.width Q^2) ≤
    (m : ℝ)^(-(9*P.σ)) * (a^2*(m : ℝ)^3)
def FaceGap (P : Params) (m : ℕ) (a : ℝ) (y : Site × ℝ) (h : THist) : Prop :=
  ∀ f, ((gaps (((cutRec m y h).acts.filter fun b => b.f = f).map (·.t))).map
    fun g => logp (qpr P m / g)).sum ≤ (m : ℝ)^P.σ * (a^2*(m : ℝ)^3)/m
def miss (E : Site × ℝ → THist → Prop) : Test := fun y => FH.ind fun h => ¬ E y h

variable {P : Params} {Φ : ℕ → History → ℝ} {m : ℕ} {hm : 0 < m}
    {w : V3_D} {o : Site} {a C R T η : ℝ}

theorem jm_miss {E : Site × ℝ → THist → Prop}
    (me : ∀ (p : Site) (w : Word) (n : ℕ) (ev : Fin n → FreeEvent),
      MeasurableSet {z : ZT n | E (p,z.1) (tH w z.2 ev)}) : JM (miss E) :=
  fun p w n ev => Measurable.ite (me p w n ev).compl measurable_const measurable_const

theorem jm_gap : JM (miss (GapSum P a m)) :=
  jm_miss fun p w _ ev => gap_msT m p w ev P a

theorem jm_count : JM (miss (CountOK P m)) := by
  refine jm_miss fun p w n ev => ?_
  unfold CountOK
  simp only [(cut_RM m p w ev).acts,List.length_map]
  exact .const _

theorem jm_plane : JM (miss (PlaneOK P m hm)) := by
  refine jm_miss fun p w n ev => ?_
  have ht := TT'_meas m (k := n)
  have hq := cut_QM m hm p (k := n)
  unfold PlaneOK
  exact ms_acts (cut_RM m p w ev) (p := fun b z => ∀ k ≤ 2^lastLevel P.B m,
    qpr P m ≤ |b.t - tplane (cutBox m hm (p,z.1)) (lastLevel P.B m) k|) fun b =>
      ms_all_nat (p := fun j k z => qpr P m ≤ |(evA (TT' m z) b).t - tplane (cutBox m hm (p,z.1)) j k|)
        (hq.lev P.B) fun j k => measurableSet_le measurable_const (abs_m ((evA_t ht b).sub (tpl_meas hq j k)))

theorem jm_seven : JM (miss (SevenOK P m hm a)) := by
  refine jm_miss fun p w n ev => ?_
  have ht := TT'_meas m (k := n)
  have hq := cut_QM m hm p (k := n)
  have h := cut_RM m p w ev
  unfold SevenOK
  simp only [Finset.sum_filter]
  refine measurableSet_le (all_sum hq P.B (f := fun U z => _) fun U =>
    .ite (measurableSet_le (width_meas hq U) measurable_const)
      ((width_meas hq U).mul (measurable_const.max (((KP_dm ht hq h U).comp fun k => (k : ℝ)).measb.sub
        ((measurable_const.mul (hq.s.pow_const _)).mul ((width_meas hq U).pow_const _))))) measurable_const) measurable_const

theorem mix_reg (hd : b₀ ∣ m) (hm : 0 < m) {X Y : Test}
    (h : ∀ y x, RegT m (0,0) x → X y x ≤ Y y x) :
    mix P Φ m w o X ≤ mix P Φ m w o Y := by
  unfold mix meanPl
  exact ENNReal.div_le_div_right (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ =>
    lintegral_mono fun _ => zf_reg hd hm (h _)) _

structure SeamEst (P : Params) (Φ : ℕ → History → ℝ) (m : ℕ) (hm : 0 < m)
    (w : V3_D) (o : Site) (a η : ℝ) : Prop where
  count : mix P Φ m w o (miss (CountOK P m)) ≤ er η * Zper P Φ m w
  plane : mix P Φ m w o (miss (PlaneOK P m hm)) ≤ er η * Zper P Φ m w
  gap : mix P Φ m w o (miss (GapSum P a m)) ≤ er η * Zper P Φ m w
  seven : mix P Φ m w o (miss (SevenOK P m hm a)) ≤ er η * Zper P Φ m w
  faces : ∀ y h, RegT m (0,0) h → GapSum P a m y h → FaceGap P m a y h

def SeamGoal (P₀ : Params) (c : DConst) : Prop :=
  ∀ R > 0, ∀ C : ℝ, ∀ η > 0, ∀ κ > 0, ∃ d : ℝ,
    ∀ P, SameFixed P₀ P → ExpOk P → D1 P c →
    ∀ m (hm : 0 < m), b₀ ∣ m → d ≤ m → ∀ a : ℝ, 0 < a → κ^2*(m : ℝ)^(2+20*P.σ) ≤ a^2*(m : ℝ)^3 →
    ∀ (Φ : ℕ → History → ℝ) (w : V3_D) (o : Site), MeasT Φ m →
      Moments P Φ m hm w o (R*(a^2*(m : ℝ)^3)) C → SeamEst P Φ m hm w o a η

end FH.DT
#print axioms FH.DT.jm_count
#print axioms FH.DT.jm_gap
#print axioms FH.DT.jm_plane
#print axioms FH.DT.jm_seven


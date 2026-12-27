/-
FH.Ins_Labels. Legal labels and the selected-event intensity bound. New times avoid the finite set of old nodes almost everywhere.
-/
import FH.Ins_Free
import FH.J17_Mark
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.HX.Cu FH.DR
open FH.HX.Sh (fib_append)
variable {ℓ M : List Ev}

variable {g : ℝ} {b : Fin 3 → ℝ} {Φ : MPot} {ext : ExtM}

open FH.HX.Sh (ms up_eq up_meas MM J J_mul J_le Sx ms_list ms_nodup)
variable {c : Case} {w : Wit}

open FH.HX.Sh (Sx_meas ne_ae' ind_t ind_f)
open FH.J17 (Legal coupon coupon_mm takeFlag forget flag_eq choose_flag)
variable {B r : ℝ} {f : FreeList → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

def Budget (rk : RankRule) (c : Case) (w : Wit) (Λ B : ℝ) : Prop :=
  ∀ {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent},
    NewTimes w.G ts → StrictMono ts → (∀ i, Interior w.Q (ts i) (ev i)) →
    blank rk c w (join w.G (inserted ts ev Λ)) ≤ BP.E B

def sumW (Q : Box) (r : ℝ) (W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞) :=
  ∑' n, er (r^n) * ∑' ev, FH.HX.Sh.ind (Legal Q ev) *
    ∫⁻ ts in Sx Q.t0 Q.t1 n, W n ts ev

theorem legal (h : Legal Q ev) (q : ts ∈ Sx Q.t0 Q.t1 n) :
    ∀ i, Interior Q (ts i) (ev i) := by
  intro i
  refine ⟨(q.2 i).1,(q.2 i).2,?_⟩
  have u := h i
  cases e : ev i with
  | pin => rw [e] at u; cases u.2
  | move x o a b a' b' => rw [e] at u; exact ⟨x,o,a,b,a',b',rfl,u.1⟩

structure Valid (rk : RankRule) (c : Case) (w : Wit) (Λ B : ℝ) : Prop where
  hm : U.MeasOk rk
  pf : U.PotOkM c.P.ε₀ c.Φ
  hg : 0 ≤ c.g
  h1 : c.g ≤ 1
  hb : n3 w.b ≤ 1
  hΛ : 0 ≤ Λ
  spend : Budget rk c w Λ B

theorem split_labels (h : Valid rk c w Λ B)
    (p : ∀ n ev, Measurable fun ts => W n ts ev) (ev : Fin n → FreeEvent) :
    (∫⁻ ts in Sx w.Q.t0 w.Q.t1 n, coupon w.Q W (ms ts ev) *
      J w.Q.t0 w.Q.t1 (fun M => total c w w.G (ms ts ev + M))) ≤
    BP.E B * (er (rate c.P Λ ^ n) *
      (FH.HX.Sh.ind (Legal w.Q ev) * ∫⁻ ts in Sx w.Q.t0 w.Q.t1 n, W n ts ev)) := by
  rw [← mul_assoc,← mul_assoc,← lintegral_const_mul _ (p n ev)]
  have a := (Set.finite_range fun v => (w.G.node v).time).countable
  refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ _)).2
    ((ne_ae' a).mono fun ts hts ht => ?_))
  rw [coupon,up_eq _ _ ht.1]
  by_cases b : Legal w.Q ev
  · have y : NewTimes w.G ts := fun i v e => hts i ⟨v,e.symm⟩
    have j := legal b ht
    have z := (free h.hm h.pf h.hg h.h1 h.hb j ht.1 h.hΛ).trans
      (mul_le_mul_left' (h.spend y ht.1 j) _)
    exact (mul_le_mul_left' z _).trans_eq (by ac_rfl)
  · rw [ind_f b];simp

theorem pay (h : Valid rk c w Λ B) (p : ∀ n ev, Measurable fun ts => W n ts ev) :
    J w.Q.t0 w.Q.t1 (fun M => coupon w.Q W (takeFlag M) * total c w w.G (forget M)) ≤
    BP.E B * sumW w.Q (rate c.P Λ) W := by
  rw [flag_eq (coupon_mm _ p) (total_mm h.hm h.pf w _),sumW,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left,← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum (split_labels h p)
#print axioms pay
end FH.Ins

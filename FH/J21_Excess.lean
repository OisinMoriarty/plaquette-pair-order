/- The positive part of every tile excess is paid only by the
   crowded cells among actual incidence candidates. -/
import FH.J21_Multiplicity
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J21
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FH.DT FH.J20
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J18 (Scope scale coef)
variable {H : ℝ}

variable {I : Finset CellT} {M : Multiset Ev}

open FH.J12 (Draw Room)
open FH.J15 (near)

variable {T : Tile} {e : Ev}

open FH.J14 (Sample)

open FH.J12 (plot)

def excess (P : Params) (d : ℝ) (r : Record) (p : Box × Tile) :=
  max 0 (KP p.1 r p.2 - P.C₀*d^(2*P.σ)*p.2.width p.1^2)

lemma extra_le {p : Box × Tile} (h : Valid m ℓ) (panel : Panel p.1 p.2)
    (thr : 0 ≤ threshold P m) (Q : Box) (lam : Record) :
    excess P m (J10.read Q lam ℓ) p ≤ extra P m Q ℓ p := by
  refine max_le (extra_nn ..) (sub_le_iff_le_add.mpr ((kp_bound Q p lam ℓ).trans ?_))
  refine le_trans ?_ (add_le_add le_rfl (cool_bound (Q := Q) h panel thr))
  unfold extra
  rw [← wsum_add]
  refine wsum_mono fun e _ => ?_
  by_cases u : J20.hot P m ℓ e <;> simp [tick,u]

lemma all_extra {i : Draw Q.s k cp}
    (g : Grid P (plot Q k cp o i θ) k) (hk : 5 ≤ k) (ℓ : List Ev) :
    let V := plot Q k cp o i θ
    (∑ p ∈ coreTiles P V k, extra P Q.L1 (coreBox V k hk) ℓ p) ≤
      number P Q.s k * seen P Q k cp o i ℓ := by
  intro V
  let B := coreBox V k hk
  have mul (c : ℝ) (f : Ev → ℝ) :
      c * wsum ℓ f = wsum ℓ (fun e => c * f e) := by
    induction ℓ with
    | nil => simp [wsum]
    | cons e L ih => unfold wsum at *; simp only [List.map_cons,List.sum_cons,mul_add,ih]
  unfold extra seen
  rw [wsum_idx,mul]
  refine wsum_mono fun e _ => ?_
  by_cases v : near Q k cp o i e.2
  · by_cases a : J20.hot P Q.L1 ℓ e
    · simpa [tick,a,v] using all_hits g B e
    · simp [tick,a]
  · have z : ∀ p, ¬ hit B p e := by
      rintro p ⟨y,h,_⟩
      exact v (J15.crossing hk (List.ne_nil_of_mem h))
    simp [tick,v,z,B,V]

def seven (P : Params) (V : Box) (k : ℕ) (r : Record) :=
  ∑ p ∈ (coreTiles P V k).filter (fun p => p.2.width p.1 ≤ 3 * V.s^P.ζ),
    p.2.width p.1 * excess P V.s r p

lemma seven_le {i : Draw Q.s k cp}
    (h : Valid Q.L1 ℓ) (s : J12.Exact Q)
    (g : Grid P (plot Q k cp o i θ) k) (hk : 5 ≤ k)
    (thr : 0 ≤ threshold P Q.L1) (lam : Record) :
    let V := plot Q k cp o i θ
    seven P V k (J10.read (coreBox V k hk) lam ℓ) ≤
      (3*Q.s^P.ζ) * (number P Q.s k * seen P Q k cp o i ℓ) := by
  intro V
  have d := (Q.hlen.trans_eq s.s3)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (all_extra g hk ℓ) (by positivity))
  rw [seven,Finset.sum_filter,Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  split
  next w =>
    refine mul_le_mul w ?_ (le_max_left _ _) (by positivity)
    have z := extra_le h (member g hp).2.2.2 thr (coreBox V k hk) lam
    rw [s.s1] at z
    exact z
  · exact mul_nonneg (by positivity) (extra_nn ..)

end FH.J21
#print axioms FH.J21.seven_le

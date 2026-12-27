/-
  Local clocks for a single raw face of Operation B. A copied face has
  no simultaneous times. A permutation and a common time translation
  leave the list of successive gaps unchanged.
-/
import FH.SH_BTable
open Filter
noncomputable section
namespace FH.QG.SH.B
open FH FH.KG
variable {m : ℕ} {hm : 0 < m} {r : CellRec} {t t' : Fin r.n → ℝ}

def side (l : Record) (f : Face) : List Action := l.acts.filter fun b => b.f = f
def clock (l : Record) (f : Face) : List ℝ := (side l f).map (·.t)

theorem time_inj (g : Geo m hm r) (ht : t ∈ r.times) : Function.Injective t := by
  intro i j h
  exact mid_uniq g (ht i) (h.symm ▸ ht j)

theorem only_hi {f : Face} (hf : f = .x1hi ∨ f = .x2hi ∨ f.temporal = true) :
    side (r.data t t') f =
      (List.ofFn fun i => (r.ev i).actHi (t i)).filter fun b => b.f = f := by
  rw [side, CellRec.data]
  simp only [List.filter_append]
  suffices ((List.ofFn fun i => (r.ev i).actLo (t' i)).filter fun b => decide (b.f = f)) = [] by rw [this, List.append_nil]
  refine List.filter_eq_nil_iff.2 fun b hb => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
  simp only [decide_eq_true_eq, CutEv.actLo, CutEv.flo]
  cases f <;> simp [Face.temporal] at hf ⊢ <;> split <;> decide

theorem only_lo {f : Face} (hf : f = .x1lo ∨ f = .x2lo) :
    side (r.data t t') f =
      (List.ofFn fun i => (r.ev i).actLo (t' i)).filter fun b => b.f = f := by
  rw [side, CellRec.data]
  simp only [List.filter_append]
  suffices ((List.ofFn fun i => (r.ev i).actHi (t i)).filter fun b => decide (b.f = f)) = [] by rw [this, List.nil_append]
  refine List.filter_eq_nil_iff.2 fun b hb => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
  simp only [decide_eq_true_eq, CutEv.actHi, CutEv.fhi]
  rcases hf with rfl | rfl <;> split <;> decide

theorem clock_unique (g : Geo m hm r) (ht : t ∈ r.times) (ht' : t' ∈ r.times) (f : Face) :
    (clock (r.data t t') f).Nodup := by
  rw [clock]
  by_cases h : f = .x1lo ∨ f = .x2lo
  · rw [only_lo h]
    refine List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) ?_
    rw [List.map_ofFn]; exact List.nodup_ofFn.2 (time_inj g ht')
  · have hh : f = .x1hi ∨ f = .x2hi ∨ f.temporal = true := by cases f <;> simp_all [Face.temporal]
    rw [only_hi hh]
    refine List.Nodup.sublist (List.Sublist.map _ (List.filter_sublist)) ?_
    rw [List.map_ofFn]; exact List.nodup_ofFn.2 (time_inj g ht)

theorem gaps_order {l l' : List ℝ} (h : l.Perm l') : gaps l = gaps l' := by
  have e : l.mergeSort (fun a b => decide (a ≤ b)) = l'.mergeSort (fun a b => decide (a ≤ b)) := by
    haveI : IsAntisymm ℝ (fun a b => a ≤ b) := ⟨fun _ _ => le_antisymm⟩
    exact List.eq_of_perm_of_sorted (r := (· ≤ ·)) ((List.mergeSort_perm _ _).trans
      (h.trans (List.mergeSort_perm _ _).symm)) (List.sorted_mergeSort' _ _) (List.sorted_mergeSort' _ _)
  unfold gaps; rw [e]

theorem zip_shift (δ : ℝ) : ∀ l l' : List ℝ,
    (((l.map (· + δ)).zip (l'.map (· + δ))).map fun q => q.2 - q.1) =
    ((l.zip l').map fun q => q.2 - q.1)
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: l, _ :: l' => by simp only [List.map_cons, List.zip_cons_cons, add_sub_add_right_eq_sub, zip_shift δ l l']

theorem gaps_shift (l : List ℝ) (δ : ℝ) : gaps (l.map (· + δ)) = gaps l := by
  have e : (l.map (· + δ)).mergeSort (fun a b => decide (a ≤ b)) =
      (l.mergeSort (fun a b => decide (a ≤ b))).map (· + δ) := by
    exact (List.map_mergeSort (r := fun a b : ℝ => decide (a ≤ b))
      (s := fun a b : ℝ => decide (a ≤ b)) (by intro a _ b _; simp)).symm
  unfold gaps; dsimp only
  have t (v : List ℝ) : (v.map (· + δ)).tail = v.tail.map (· + δ) := by cases v <;> rfl
  rw [e, t, zip_shift]

theorem logp_sum {p q : ℝ} (hp : 0 < p) (h : p ≤ q) (l : List ℝ) :
    (l.map fun g => logp (p / g)).sum ≤ (l.map fun g => logp (q / g)).sum := by
  induction l with
  | nil => simp
  | cons g l ih =>
    simp only [List.map_cons, List.sum_cons]
    refine add_le_add ?_ ih
    by_cases hg : g = 0
    · simp [hg]
    have hq : 0 < q := hp.trans_le h
    unfold logp
    rw [Real.log_div hp.ne' hg, Real.log_div hq.ne' hg]
    exact max_le_max le_rfl (sub_le_sub (Real.log_le_log hp h) le_rfl)

theorem q_small {P : Params} (hs : 0 < P.σ) :
    ∃ d : ℝ, ∀ m : ℕ, d ≤ m → qAp P m ≤ qpr P m / 2 := by
  let c := (2 * (P.K : ℝ)^2) ^ (-(4 * P.σ))
  have hc : c < 1 := by
    by_cases h : P.K = 0
    · simp only [c, h, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
        Real.zero_rpow (by linarith : -(4 * P.σ) ≠ 0)]
      exact zero_lt_one
    · have : (1 : ℝ) ≤ P.K := by exact_mod_cast (show 1 ≤ P.K by omega)
      exact Real.rpow_lt_one_of_one_lt_of_neg (by nlinarith) (by linarith)
  obtain ⟨d, hd⟩ := eventually_atTop.1 ((tendsto_rpow_atTop (show 0 < 4 * P.σ by positivity)).eventually_ge_atTop
    (Real.log 2 / (1 - c)))
  refine ⟨d, fun m hm => ?_⟩
  have h := (div_le_iff₀ (by linarith : 0 < 1 - c)).1 (hd m hm)
  change Real.exp (-((m : ℝ)^(4 * P.σ))) ≤ Real.exp (-(c * (m : ℝ)^(4 * P.σ))) / 2
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc _ = Real.exp (-((m : ℝ)^(4 * P.σ)) + Real.log 2) := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

#print axioms clock_unique
#print axioms gaps_shift
#print axioms logp_sum
#print axioms q_small
end FH.QG.SH.B

/-
  A pointwise charge on each action suffices to bound the intermediate
  gaps in a terminal, without taking a minimum over all of its gaps.
-/
import FH.SH_RGap
noncomputable section
namespace FH.QG.SH.R
open FH FH.R7
variable {q U : ℝ} {l : List Action} {p : Action → ℝ} {W : Box} {r : Record}

def tally (p : Action → ℝ) (r : Record) := (r.acts.map p).sum
structure Timing (q : ℝ) (p : Action → ℝ) (W : Box) (r : Record) : Prop where
  hq : 0 < q
  q1 : q ≤ 1
  nd : (r.acts.map (·.t)).Nodup
  ends : ∀ a ∈ r.acts, q ≤ a.t - W.t0 ∧ q ≤ W.t1 - a.t
  nn : ∀ a, 0 ≤ p a
  fee : ∀ a ∈ r.acts, ∀ b ∈ r.acts, a.t < b.t → lam1 (b.t-a.t) ≤ Real.log (1/q) + p a

theorem gap_total (hp : ∀ a, 0 ≤ p a) (ls : l.Pairwise fun a b => a.t < b.t)
    (hf : ∀ a ∈ l, ∀ b ∈ l, a.t < b.t → lam1 (b.t-a.t) ≤ Real.log (1/q) + p a)
    (hU : 0 ≤ U + Real.log (1/q)) :
    gsm (fun g => U + lam1 g) (l.map (·.t)) ≤ l.length * (U + Real.log (1/q)) + (l.map p).sum := by
  induction l with
  | nil => simp [gsm]
  | cons x l ih =>
    obtain ⟨h1,h2⟩ := List.pairwise_cons.1 ls
    have h3 := ih h2 (fun a ha b hb => hf a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
    cases l with
    | nil =>
      simp only [List.map_singleton, gsm, gsum,List.length_singleton,Nat.cast_one,one_mul,
        List.sum_singleton]
      exact add_nonneg hU (hp x)
    | cons y l =>
      have hxy := hf x List.mem_cons_self y (List.mem_cons_of_mem x List.mem_cons_self)
        (h1 y List.mem_cons_self)
      simp only [List.map_cons,List.length_cons,List.sum_cons,gsm,gsum] at h3 ⊢
      push_cast at h3 ⊢
      linarith only [hxy,h3]

theorem Timing.total (h : Timing q p W r) (hu : 0 ≤ U) :
    gsm (fun g => U + lam1 g) (((srt r.acts).map tu).map (·.1)) ≤
      r.acts.length * (U + Real.log (1/q)) + tally p r := by
  have hq := Real.log_nonneg (show 1 ≤ 1/q from (le_div_iff₀ h.hq).2 (by simpa using h.q1))
  have ep := srt_perm r.acts
  have h1 := gap_total h.nn (srt_lt h.nd)
    (fun a ha b hb => h.fee a (ep.subset ha) b (ep.subset hb)) (add_nonneg hu hq)
  rw [ep.length_eq,(ep.map p).sum_eq] at h1
  rw [List.map_map]
  exact h1

#print axioms Timing.total
end FH.QG.SH.R

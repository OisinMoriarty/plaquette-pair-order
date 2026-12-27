/-
Schedule the prescribed actions of each group, with the ordinary moves in the interval immediately preceding them.
-/
import FH.T8_Block
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.T8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

variable {d t T U δ : ℝ} {w v : Word} {g : List Action} {K : ℕ}

def wall (g : List Action) := (g.map atom).map It.act

theorem wall_acs (g : List Action) : acs (wall g) = g.map atom := by
  induction g with
  | nil => rfl
  | cons a g ih => exact congrArg (List.cons (atom a)) ih

theorem wall_frs (g : List Action) : frs (wall g) = [] := by
  induction g with
  | nil => rfl
  | cons a g ih => exact ih

theorem wall_run (g : List Action) (w : Word) : runI (wall g) w = run (g.map atom) w := by
  induction g generalizing w with
  | nil => rfl
  | cons a g ih =>
    change (runUnits (atom a).us w).bind (runI (wall g)) =
      (runUnits (atom a).us w).bind (run (g.map atom))
    rw [funext ih]

theorem wall_block (d : ℝ) (diff : g.Pairwise fun a b => a.u.x ≠ b.u.x)
    (ord : g.Pairwise fun a b => a.t ≤ b.t) (hin : ∀ a ∈ g, t < a.t ∧ a.t ≤ T)
    (hr : run (g.map atom) w = some v) : Block R d t T w v g 0 (wall g) := by
  refine ⟨?_,?_,List.Perm.of_eq (wall_acs g), by rw [wall_frs];simp,
    by rw [wall_frs];simp,by rw [wall_run,hr]⟩
  · intro x hx r h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
    change r = a.t at h; rw [h]; exact hin a ha
  · unfold wall
    rw [List.pairwise_map,List.pairwise_map]
    refine (ord.and diff).imp fun {a b} h => Or.inr ⟨atom a,atom b,rfl,rfl,Or.inr ⟨h.1,?_⟩⟩
    simpa [atom] using h.2

theorem time_order (g : List Action) : (R7.srt g).Pairwise fun a b => a.t ≤ b.t := by
  refine (List.sorted_mergeSort (le := fun a b : Action => decide (a.t ≤ b.t))
    (fun a b c h1 h2 => ?_) (fun a b => ?_) g).imp fun h => by simpa using h
  · simp only [decide_eq_true_eq] at *; exact h1.trans h2
  · simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _

def width (δ : ℝ) (K : ℕ) : ℝ := δ / (K + 1)
theorem width_pos (h : 0 < δ) (K : ℕ) : 0 < width δ K := by unfold width; positivity
theorem budget (h : 0 < δ) (K : ℕ) : K * width δ K < δ := by
  unfold width
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

theorem one (h : R7.Rect R D) (hm : 16 ≤ R.card) (hk : moves R.card D ≤ K)
    (hw : Mobile R w) (hc : |(count R w : ℝ) - R.card| ≤ (R.card : ℝ) / 4)
    (hs : 8 * g.length ≤ R.card) (diff : g.Pairwise fun a b => a.u.x ≠ b.u.x)
    (inside : ∀ a ∈ g, a.u.x ∈ R) (hd : 0 < δ) (ht : t + δ ≤ T)
    (hin : ∀ a ∈ g, t + δ ≤ a.t ∧ a.t ≤ T) :
    ∃ v p, Block R (width δ K) t T w v g K p ∧ count R v = count R w + sumDn g ∧
      parity R v = parity R w + dp g ∧ Mobile R v := by
  have hp := srt_perm g
  obtain ⟨u,v,reach,rv,nv,pv,mob⟩ := stage h hm hw hc (by rw [hp.length_eq]; exact hs)
    (hp.symm.pairwise diff (fun g => g.symm)) (fun a ha => inside _ (hp.mem_iff.mp ha))
  let b := t + K * width δ K
  have bh : b < t + δ := add_lt_add_left (budget hd K) _
  have bl : t ≤ b := le_add_of_nonneg_right (mul_nonneg (by positivity) (width_pos hd K).le)
  obtain ⟨p,free⟩ := moves_block (reach.mono hk le_rfl) (width_pos hd K).le (le_refl b)
  have acts := wall_block (R := R) (width δ K) (hp.symm.pairwise diff (fun g => g.symm))
    (time_order g) (fun a ha => let h := hin a (hp.mem_iff.mp ha); And.intro (bh.trans_le h.1) h.2) rv
  have comb := free.cat acts bl (bh.le.trans ht)
  rw [List.nil_append, add_zero] at comb
  refine ⟨v,_,{comb with act := comb.act.trans (hp.map atom)},?_,?_,mob⟩
  · rw [nv]; unfold sumDn; rw [(hp.map (fun a : Action => a.u.dn)).sum_eq]
  · rw [pv]; unfold dp; rw [(hp.map (fun a : Action => a.u.dpar)).sum_eq]

end FH.T8

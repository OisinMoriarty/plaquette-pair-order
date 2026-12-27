/-
The selected current of C86F_Flow is bounded for every nonzero matrix entry,
pins included. A pin changes the total count, so no flow on bonds has its
charge change as divergence and the selected current is zero. Hence the
slopes of the z probes are bounded once zero entries are given slope zero.
-/
import FH.C86F_Letters
import Batteries.Tactic.OpenPrivate

open Matrix FH.HI FH.P FH.PA FH.R6
noncomputable section
namespace FH.C86F
open Classical
variable {s : FHG.Shape} {X : Finset s.V} {n : ℕ} {c : s.V → ℤ}

theorem fw_total (h : FW X n c) : ∑ x, c x = 0 := by
  obtain ⟨f, hf⟩ := cert_iff.mp h
  rw [← Finset.sum_congr rfl fun x _ => hf.balance x]
  unfold dv
  rw [Finset.sum_sub_distrib, Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset s.V))]
  simp

open private pick from FH.C86F_Flow in
theorem route_total (h : ∑ x, c x ≠ 0) : route X c = 0 := by
  have h1 : ¬ ∃ k, FW X k c := fun ⟨_, a⟩ => h (fw_total a)
  have h2 : ¬ ∃ k, FW X k (-c) := fun ⟨_, a⟩ => h (by
    have := fw_total a
    simpa [Finset.sum_neg_distrib] using this)
  unfold route pick
  simp [h1, h2]

variable {D : Local} {b : SBas D} {l : Lt s} {β α : s.V → b.Λ} {ε : ℝ} {hor : Bool}

theorem Shift.congr' {I V : Type} [Fintype I] [DecidableEq I] {q : I → V → ℤ} {z w : V → ℤ}
    {A : Matrix I I ℂ} (h : Shift q z A) (e : z = w) : Shift q w A := e ▸ h

theorem pin_shift (hD : D.Good) (ε : ℝ) (hor : Bool) (p : s.V × Bool) :
    Shift (doubled (occupation none)) (point p.1 (if p.2 then 2 else -2))
      (Lt.mat D ε hor (.inr (.inr (.inr (.inr (.inr (.inl p))))))) := by
  have h : Shift (doubled (occupation none)) (point p.1 (if p.2 then 2 else -2))
      (PA.tw2 s (if p.2 then (D.bF p.1)ᴴ else D.bF p.1)) := by
    have h0 := pair_shift none hD p.1
    have e : pairUnits none = 2 := by decide
    rw [e] at h0
    cases p.2
    · refine (show Shift _ _ (two (D.bF p.1)) from h0.both).congr' ?_
      funext x; simp only [Pi.neg_apply, point]; split <;> simp
    · have h1 := h0.star
      rw [neg_neg] at h1
      exact h1.both
  exact (h.left (local_QQ none hD _)).right (local_QQ none hD _)

theorem source_total (hD : D.Good) (hs : l.src ≠ 0) (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    ∑ x, delta b β α x ≠ 0 := by
  rcases l with p | p | p | p | p | p | p | p
  all_goals first | exact (hs rfl).elim | skip
  obtain ⟨u,v,hu,hm,hv⟩ := sit_witness hn
  have h := pin_shift hD ε hor p u v hm
  have e : ∀ x, delta b β α x = point p.1 (if p.2 then 2 else -2) x := by
    intro x
    rw [← h x]
    have h1 := basis_count none hu x
    have h2 := basis_count none hv x
    have h3 : delta b β α x = labelCount none b (β x) - labelCount none b (α x) := by
      simp [delta, labelCount, species]
    rw [h3, h1, h2]; ring
  rw [Finset.sum_congr rfl fun x _ => e x]
  unfold point
  rw [Finset.sum_ite_eq' Finset.univ p.1, if_pos (Finset.mem_univ _)]
  split <;> decide

/-- A pin carries no current: its charge does not come over a bond. -/
theorem current_source (hD : D.Good) (hs : l.src ≠ 0)
    (hn : sit b s (l.mat D ε hor) β α ≠ 0) : current b l β α = 0 := by
  unfold current
  rw [route_total (source_total hD hs hn)]
  funext e
  simp [half]

/-- The l1 bound for every nonzero entry of every letter. -/
theorem current_bound (hD : D.Good) (hn : sit b s (l.mat D ε hor) β α ≠ 0) :
    ∑ e, |current b l β α e| ≤ (l.deg : ℝ) / 2 := by
  by_cases hs : l.src = 0
  · exact current_half_mass hD hs hn
  · rw [current_source hD hs hn]
    simp only [Pi.zero_apply, abs_zero, Finset.sum_const_zero]
    positivity

#print axioms fw_total
#print axioms route_total
#print axioms source_total
#print axioms current_source
#print axioms current_bound
end FH.C86F

/-
TT: an action standing exactly at the cut of the clock is moved slightly to the right. Nothing changes
outside the time cell to the right of the cut.
-/
import FH.TT_Rot
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J]

theorem vl_same (α : Nm d) (t t' : Fin α.1 → ℝ) (x : Pl d) (s : ℝ) (h : ∀ i, t i ≤ s ↔ t' i ≤ s) :
    vl (⟨α,t⟩ : Hs d) x s = vl (⟨α,t'⟩ : Hs d) x s := by
  by_cases q : ∃ i, t i ≤ s ∧ At (⟨α,t⟩ : Hs d) x i
  · obtain ⟨i,a,b,c⟩ := last_ex (ω:=(⟨α,t⟩ : Hs d)) (· ≤ s) q
    rw [vl_last a b c]
    exact (vl_last (ω:=(⟨α,t'⟩ : Hs d)) (i:=i) ((h i).1 a) b fun j p r => c j ((h j).2 p) r).symm
  · push_neg at q
    rw [vl_none (ω:=(⟨α,t⟩ : Hs d)) q]
    exact (vl_none (ω:=(⟨α,t'⟩ : Hs d)) fun j p => q j ((h j).2 p)).symm

theorem nudge {ω : Hs d} (hc : Can J ω) (c : ℕ) (hJ : c < J) : ∃ ω' : Hs d, Can J ω' ∧ ω'.1 = ω.1 ∧
    (∀ a ∈ acs ω', a.1 ≠ (c:ℝ)) ∧ ∀ t : ℝ, ¬ ((c:ℝ) ≤ t ∧ t < c+1) →
      (∀ a : Ac d, (t,a) ∈ acs ω' ↔ (t,a) ∈ acs ω) ∧ ∀ x, vl ω' x t = vl ω x t := by
  obtain ⟨α,t⟩ := ω
  obtain ⟨b,b0,b1,b2,-⟩ := gap t t (show (c:ℝ) < c+1 by linarith)
  have cJ : (c:ℝ)+1 ≤ J := by exact_mod_cast hJ
  let r : ℝ := (c+b)/2
  have r0 : (c:ℝ) < r := by simp only [r]; linarith
  have r1 : r < b := by simp only [r]; linarith
  let τ : Fin α.1 → ℝ := fun i => if t i = c then r else t i
  have t0 : ∀ {i}, t i = c → τ i = r := fun h => if_pos h
  have t1 : ∀ {i}, t i ≠ c → τ i = t i := fun h => if_neg h
  have mono : ∀ {i j}, t i < t j → τ i < τ j := by
    intro i j h
    by_cases p : t i = c <;> by_cases q : t j = c
    · rw [p,q] at h; exact absurd h (lt_irrefl _)
    · rw [t0 p,t1 q]; exact r1.trans_le (b2 j (p ▸ h))
    · rw [t1 p,t0 q]; exact (q ▸ h).trans r0
    · rwa [t1 p,t1 q]
  have same : ∀ {i j}, t i = t j → τ i = τ j := fun h => by simp only [τ,h]
  have inj : ∀ {i j}, τ i = τ j → t i = t j := by
    intro i j h
    rcases lt_trichotomy (t i) (t j) with q|q|q
    · exact absurd h (mono q).ne
    · exact q
    · exact absurd h (mono q).ne'
  refine ⟨⟨α,τ⟩,⟨?_,?_,hc.gd,fun i j n e => hc.dj i j n (inj e)⟩,rfl,?_,?_⟩
  · intro i j h
    have k := Prod.Lex.toLex_lt_toLex.1 (hc.ord h)
    refine Prod.Lex.toLex_lt_toLex.2 ?_
    rcases k with q|⟨q,s⟩
    · exact .inl (mono q)
    · exact .inr ⟨same q,s⟩
  · intro i
    change 0 < τ i ∧ τ i < J
    by_cases p : t i = c
    · rw [t0 p]; exact ⟨(Nat.cast_nonneg c).trans_lt r0,by linarith⟩
    · rw [t1 p]; exact hc.tm i
  · rintro a m
    obtain ⟨i,rfl⟩ := mem_acs'.1 m
    change τ i ≠ c
    by_cases p : t i = c
    · rw [t0 p]; exact r0.ne'
    · rwa [t1 p]
  · intro s hs
    have cases : ∀ {i}, t i = c → τ i ≠ s := fun p e => hs ⟨by rw [← e,t0 p]; exact r0.le,by rw [← e,t0 p]; linarith⟩
    constructor
    · intro a
      rw [mem_acs',mem_acs']
      refine exists_congr fun i => ?_
      change (τ i,_) = (s,a) ↔ (t i,_) = (s,a)
      rw [Prod.mk.injEq,Prod.mk.injEq]
      refine and_congr_left fun _ => ?_
      by_cases p : t i = c
      · exact iff_of_false (cases p) fun e => hs ⟨by rw [← e,p],by rw [← e,p]; linarith⟩
      · rw [t1 p]
    · intro x
      refine vl_same α τ t x s fun i => ?_
      by_cases p : t i = c
      · rw [t0 p,p]
        rcases lt_or_ge s c with q|q
        · exact iff_of_false (not_le.2 (q.trans r0)) (not_le.2 q)
        · have : (c:ℝ)+1 ≤ s := not_lt.1 fun u => hs ⟨q,u⟩
          exact iff_of_true (by linarith) q
      · rw [t1 p]
end FH.TT
#print axioms FH.TT.nudge

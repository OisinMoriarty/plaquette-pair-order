/-
Single-site telescoping with the correct half-open conventions, including the wrapped interval.
-/
import FH.CY_TArc
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

theorem InTrial.between (r : InTrial Q e G ω) (q : inS Q x)
    (a : 0 < t) (m : t ≤ md J Q.t0 → inT Q J 0)
    (k : ∀ i, Segment (md J Q.t0) t (ω.2 i) → inT Q J (ω.2 i)) :
    ((vm ω x t).n:ℤ) - (e.1 x).n =
       ∑ i, if Segment (md J Q.t0) t (ω.2 i) then dnx ω x i else 0 := by
  have cons : ∀ i, Segment (md J Q.t0) t (ω.2 i) → R6.At ω x i →
      vm ω x (ω.2 i) = inL ω x i := by
    intro i h z
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp z
    rw [r.kin.1 i x p hp ⟨q,k i h⟩]
    unfold inL
    rw [hp]
    rfl
  have w := (r.kin.2.1 _ q).1
  by_cases cut : md J Q.t0 < t
  · simp only [Segment,if_pos cut] at cons ⊢
    have z := tele r.can (x:=x) _ cut rfl fun i p v => cons i ⟨p,v⟩
    rwa [w] at z
  have mid := m (not_lt.mp cut)
  simp only [Segment,if_neg cut] at cons ⊢
  have z := tele r.can (x:=x) _ (md_pos (J:=J) Q.t0).2 rfl
    fun i p _ => cons i (.inl p)
  have f := tele r.can (x:=x) _ a rfl fun i _ p => cons i (.inr p)
  have ve : vl ω x 0 = ω.1.2.1 x := vl_none fun i h => (not_lt.mpr h (r.can.tm i).1).elim
  rw [moment_cut (fun i => (r.can.tm i).2.ne), r.kin.2.2 x ⟨q,mid⟩, w] at z
  rw [ve] at f
  have g := congrArg₂ (· + ·) z f
  dsimp only at g
  rw [←Finset.sum_add_distrib] at g
  refine Eq.trans (by ring) (g.trans (Finset.sum_congr rfl fun i _ => ?_))
  simp only [(r.can.tm i).1,(r.can.tm i).2,true_and,and_true]
  split_ifs <;> first | simp;done | grind

theorem InTrial.ends (r : InTrial Q e G ω) (l : Q.len < J) (q : inS Q x) :
    ((e.2.1 x).n:ℝ) - (e.1 x).n =
      ∑ i, if inT Q J (ω.2 i) then (dnx ω x i:ℝ) else 0 := by
  have a := mdR_pos (J:=J) Q.t1
  have k := fun i => in_segment l (r.can.tm i).1 (r.can.tm i).2
  have h := r.between q a.1 (wrap l) (fun i => (k i).mpr)
  rw [(r.kin.2.1 _ q).2] at h
  simp only [k]
  exact_mod_cast h

theorem InTrial.atTime (r : InTrial Q e G ω) (l : Q.len < J) (q : inS Q x)
    (a : 0 < t) (b : t < J) (n : ∀ i, ω.2 i ≠ t) :
    (if inT Q J t then ((vl ω x t).n:ℝ) else 0) =
      gateT Q J t * (e.1 x).n +
      ∑ i, tick Q J (ω.2 i) t *
        (if inT Q J (ω.2 i) then (dnx ω x i:ℝ) else 0) := by
  by_cases p : inT Q J t
  · have hp := (in_segment l a b).mp p
    have m : t ≤ md J Q.t0 → inT Q J 0 := by
      intro h
      exact wrap l (by unfold Segment at hp;split at hp <;> grind)
    have s := fun i => in_segment l (r.can.tm i).1 (r.can.tm i).2
    have k : ∀ i, Segment (md J Q.t0) t (ω.2 i) → inT Q J (ω.2 i) :=
      fun i g => (s i).mpr (segment_trans hp g)
    have z := r.between q a m k
    rw [moment_cut n] at z
    have c : ((vl ω x t).n:ℝ) - (e.1 x).n =
       ∑ i, if Segment (md J Q.t0) t (ω.2 i) then (dnx ω x i:ℝ) else 0 := by
      exact_mod_cast z
    simp only [p,if_true,gateT,one_mul]
    rw [←sub_eq_iff_eq_add',c]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [tick_arc l p (n i)]
    split_ifs <;> first | simp;done | grind
  simp [p,tick,gateT]

#print axioms InTrial.atTime
end FH.CY

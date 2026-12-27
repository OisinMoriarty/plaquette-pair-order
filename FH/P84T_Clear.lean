/-
The P84R_02 clearing argument with an inherited numbering and
an independently chosen compatible graph for each trial centre.
-/
import FH.P84T_Arena
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH P84R Classical
variable {D u K R gain : ℝ}
namespace Arena
variable {c : Arena} {e : Option FHG.Flag} {x : V3} {B : ℝ≥0∞}

def Exit (c : Arena) (e : Option FHG.Flag) (x : V3) (u : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ᵐ v ∂volume.restrict (cubeS (1/8) u),
    c.single e x u (FHG.cand fixedPhase x u v) ≤ paid u * B

def Above (c : Arena) (x : V3) (K u R : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ v, u ≤ v → K*v ≤ R → c.Exit (some (fresh x v)) x (K*v) B

theorem iterate (m : FH.K.PMeas c.Φ) (k : 2 ≤ K)
    (hu : 1024 ≤ u) (uR : u ≤ R) (first : c.Exit e x u B) (steps : c.Above x K u R B) :
    ∃ v, u ≤ v ∧ v ≤ R ∧ R < K*v ∧
      c.total e ≤ c.total (some (fresh x v)) + discount u * B := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (R/u) (show 1 < K by linarith)
  have last := (div_lt_iff₀ (show 0 < u by linarith)).mp hj
  clear hj
  induction j generalizing e u with
  | zero => rw [pow_zero,one_mul] at last; linarith
  | succ j ih =>
    have one := c.step m e x (show 0 < u by linarith) first
    have km : 2*u ≤ K*u := by nlinarith
    rcases le_or_gt (K*u) R with h|h
    · have i : u ≤ K*u := by linarith
      obtain ⟨v,vl,vr,stop,w⟩ :=
        ih (show 1024 ≤ K*u by linarith) h (steps u le_rfl h)
          (fun y hy => steps y (i.trans hy)) (by rwa [← mul_assoc,← pow_succ])
      refine ⟨v,i.trans vl,vr,stop,one.trans ((add_le_add w le_rfl).trans ?_)⟩
      rw [add_assoc]
      exact add_le_add le_rfl (rates hu km B)
    refine ⟨u,le_rfl,uR,h,one.trans (add_le_add le_rfl ?_)⟩
    exact (le_add_left le_rfl).trans (rates hu le_rfl B)

theorem ladder (m : FH.K.PMeas c.Φ) (k : 2 ≤ K)
    (hu : 1024 ≤ u) (uR : u ≤ R) (first : c.Exit e x u B) (steps : c.Above x K u R B)
    (small : gain ≤ 2*(u/2)^(3/2:ℝ)) :
    ∃ v, u ≤ v ∧ v ≤ R ∧ R < K*v ∧
      expW gain * c.total e ≤ (1/8)*B + expW gain * c.total (some (fresh x v)) := by
  obtain ⟨v,l,r,t,w⟩ := iterate m k hu uR first steps
  refine ⟨v,l,r,t,(mul_le_mul_left' w _).trans ?_⟩
  rw [mul_add,add_comm,← mul_assoc]
  exact add_le_add (mul_le_mul' (small_premium hu small) le_rfl) le_rfl

theorem single_zero (Q : Box)
    (h : ¬∃ h, Admitted c.P c.H Q (recordAt h actual (c.localGraph x u) Q)) :
    c.single e x u Q = 0 := by
  have z : ∀ hh, c.check x u Q hh = 0 := fun x => if_neg (fun p => h ⟨x,p⟩)
  simp [single,val,FHG.ZT,z]

theorem exit_of_fixed (s : Set ℝ) (a : s.Countable) (hu : 1024 ≤ u)
    (h : ∀ Q : Box, RiskF.Fit x u Q → Q.t0 ∉ s → Q.t1 ∉ s →
      (∃ h, Admitted c.P c.H Q (recordAt h actual (c.localGraph x u) Q)) →
      c.single e x u Q ≤ paid u * B) : c.Exit e x u B := by
  filter_upwards [avoid_faces s a x u,ae_restrict_mem (meas_cube1 (1/8) u)] with v f w
  let Q := FHG.cand fixedPhase x u v
  by_cases b : ∃ h, Admitted c.P c.H Q (recordAt h actual (c.localGraph x u) Q)
  · exact h Q (RiskF.fits fixedPhase x hu w) f.1 f.2 b
  exact (single_zero (e:=e) Q b).trans_le (zero_le _)

def Regular (c : Arena) (x : V3) (D R : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ F : FHG.Flag, F.x = x → ∑' ph, F.law ph = 1 → (c.P.B:ℝ) ≤ F.r →
    D ≤ c.P.K*F.r → c.P.K*F.r ≤ R → c.Exit (some F) x (c.P.K*F.r) B

theorem above (b : c.Regular x D R B) (k : 2 ≤ (c.P.K:ℝ)) (hu : 1024 ≤ u)
    (l : D ≤ u) (j : (c.P.B:ℝ) ≤ u) : c.Above x c.P.K u R B := by
  intro v hv h
  have t : v ≤ (c.P.K:ℝ)*v := by nlinarith
  exact b (fresh x v) rfl (fresh_law x v) (j.trans hv) (l.trans (hv.trans t)) h

theorem clearing_flag (m : FH.K.PMeas c.Φ) (k : 2 ≤ (c.P.K:ℝ))
    (b : c.Regular x D R B) (F : FHG.Flag) (point : F.x = x)
    (law : ∑' ph, F.law ph = 1) (j : (c.P.B:ℝ) ≤ F.r) (d : 1024 ≤ D)
    (lo : D ≤ c.P.K*F.r) (hi : c.P.K*F.r ≤ R) :
    ∃ v, c.P.K*F.r ≤ v ∧ v ≤ R ∧ R < c.P.K*v ∧
      expW (F.r ^ (3/2:ℝ)) * c.total (some F) ≤
        (1/8)*B + expW (F.r ^ (3/2:ℝ)) * c.total (some (fresh x v)) := by
  have z : 0 ≤ F.r := (Nat.cast_nonneg _).trans j
  have q : F.r ≤ c.P.K*F.r/2 := by nlinarith
  refine ladder m k (d.trans lo) hi (b F point law j lo hi)
    (above b k (d.trans lo) lo (by linarith)) ?_
  have t := Real.rpow_le_rpow z q (show (0:ℝ) ≤ 3/2 by norm_num)
  linarith [Real.rpow_nonneg z (3/2:ℝ)]

theorem clearing_edge (m : FH.K.PMeas c.Φ) (k : 2 ≤ (c.P.K:ℝ))
    (b : c.Regular x D R B) (d : 1024 ≤ D) (j : (c.P.B:ℝ) ≤ D)
    (hi : D ≤ R) (terminal : c.Exit none x D B) :
    ∃ v, D ≤ v ∧ v ≤ R ∧ R < c.P.K*v ∧
      c.total none ≤ (1/8)*B + c.total (some (fresh x v)) := by
  obtain ⟨v,l,h,p,w⟩ := ladder m k d hi terminal
    (above b k d le_rfl j) (gain:=0) (by have : 0 ≤ D := by linarith
                                         positivity)
  rw [expW_zero,one_mul,one_mul] at w
  exact ⟨v,l,h,p,w⟩

#print axioms single_zero
#print axioms iterate
#print axioms ladder
#print axioms exit_of_fixed
#print axioms clearing_flag
#print axioms clearing_edge
end Arena
end P84T

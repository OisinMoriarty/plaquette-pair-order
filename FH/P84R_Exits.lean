/-
Only fixed single cubes away from any prescribed countable set of face
times need to be estimated. The first edge test uses the terminal scale.
-/
import FH.P84R_Ladder
import FH.RF_Geometry
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH K Classical
variable {D u R : ℝ} {x : V3} {B : ℝ≥0∞}

theorem avoid_offset (s : Set ℝ) (a : s.Countable) (b : ℝ) :
    ∀ᵐ v : V3 ∂volume, b + v.2.2 ∉ s := by
  rw [ae_iff]
  have z := (a.image (fun q => q-b)).measure_zero (μ:=volume)
  apply measure_mono_null (t:=Set.univ ×ˢ (Set.univ ×ˢ ((fun q => q-b) '' s)))
  · intro v hv
    exact ⟨Set.mem_univ _,Set.mem_univ _,b+v.2.2,not_not.mp hv,by ring⟩
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod,z]
  simp

theorem avoid_faces (s : Set ℝ) (a : s.Countable) (x : V3) (u : ℝ) :
    ∀ᵐ v ∂volume.restrict (cubeS (1/8) u),
      (FHG.cand fixedPhase x u v).t0 ∉ s ∧ (FHG.cand fixedPhase x u v).t1 ∉ s := by
  apply ae_restrict_of_ae
  filter_upwards [avoid_offset s a (x.2.2-u/2),
    avoid_offset s a (x.2.2-u/2+(if 0<u then u else 1))] with v p q
  simp only [FHG.cand,Box.t1]
  exact ⟨by rwa [show x.2.2+v.2.2-u/2 = x.2.2-u/2+v.2.2 by ring],
    by rwa [show x.2.2+v.2.2-u/2+(if 0<u then u else 1) =
      x.2.2-u/2+(if 0<u then u else 1)+v.2.2 by ring]⟩

namespace Context
variable {c : Context} {e : Option FHG.Flag}

theorem single_zero (Q : Box)
    (h : ¬∃ h, Admitted c.P c.H Q (recordAt h (T.pull c.rk) c.A Q)) :
    c.single e Q = 0 := by
  have z : ∀ x, c.check Q x = 0 := fun x => if_neg (fun p => h ⟨x,p⟩)
  simp [single,val,FHG.ZT,z]

theorem exit_of_fixed (s : Set ℝ) (a : s.Countable) (hu : 1024 ≤ u)
    (h : ∀ Q : Box, RiskF.Fit x u Q → Q.t0 ∉ s → Q.t1 ∉ s →
      (∃ h, Admitted c.P c.H Q (recordAt h (T.pull c.rk) c.A Q)) →
      c.single e Q ≤ paid u * B) : c.Exit e x u B := by
  filter_upwards [avoid_faces s a x u,ae_restrict_mem (meas_cube1 (1/8) u)] with v f w
  let Q := FHG.cand fixedPhase x u v
  by_cases b : ∃ h, Admitted c.P c.H Q (recordAt h (T.pull c.rk) c.A Q)
  · exact h Q (RiskF.fits fixedPhase x hu w) f.1 f.2 b
  exact (single_zero (e:=e) Q b).trans_le (zero_le _)

def Regular (c : Context) (x : V3) (D R : ℝ) (B : ℝ≥0∞) : Prop :=
  ∀ F : FHG.Flag, F.x = x → ∑' ph, F.law ph = 1 → (c.P.B:ℝ) ≤ F.r →
    D ≤ c.P.K*F.r → c.P.K*F.r ≤ R → c.Exit (some F) x (c.P.K*F.r) B

theorem above (b : c.Regular x D R B) (k : 2 ≤ (c.P.K:ℝ)) (hu : 1024 ≤ u)
    (l : D ≤ u) (j : (c.P.B:ℝ) ≤ u) : c.Above x c.P.K u R B := by
  intro v hv h
  have t : v ≤ (c.P.K:ℝ)*v := by nlinarith
  exact b (fresh x v) rfl (fresh_law x v) (j.trans hv) (l.trans (hv.trans t)) h

theorem clearing_flag (a : RkM c.rk) (m : PMeas c.Φ) (k : 2 ≤ (c.P.K:ℝ))
    (b : c.Regular x D R B) (F : FHG.Flag) (point : F.x = x)
    (law : ∑' ph, F.law ph = 1) (j : (c.P.B:ℝ) ≤ F.r) (d : 1024 ≤ D)
    (lo : D ≤ c.P.K*F.r) (hi : c.P.K*F.r ≤ R) :
    ∃ v, c.P.K*F.r ≤ v ∧ v ≤ R ∧ R < c.P.K*v ∧
      expW (F.r ^ (3/2:ℝ)) * c.total (some F) ≤
        (1/8)*B + expW (F.r ^ (3/2:ℝ)) * c.total (some (fresh x v)) := by
  have z : 0 ≤ F.r := (Nat.cast_nonneg _).trans j
  have q : F.r ≤ c.P.K*F.r/2 := by nlinarith
  refine ladder a m k (d.trans lo) hi (b F point law j lo hi)
    (above b k (d.trans lo) lo (by linarith)) ?_
  have t := Real.rpow_le_rpow z q (show (0:ℝ) ≤ 3/2 by norm_num)
  linarith [Real.rpow_nonneg z (3/2:ℝ)]

theorem clearing_edge (a : RkM c.rk) (m : PMeas c.Φ) (k : 2 ≤ (c.P.K:ℝ))
    (b : c.Regular x D R B) (d : 1024 ≤ D) (j : (c.P.B:ℝ) ≤ D)
    (hi : D ≤ R) (terminal : c.Exit none x D B) :
    ∃ v, D ≤ v ∧ v ≤ R ∧ R < c.P.K*v ∧
      c.total none ≤ (1/8)*B + c.total (some (fresh x v)) := by
  obtain ⟨v,l,h,p,w⟩ := ladder a m k d hi terminal
    (above b k d le_rfl j) (gain:=0) (by have : 0 ≤ D := by linarith
                                         positivity)
  rw [expW_zero,one_mul,one_mul] at w
  exact ⟨v,l,h,p,w⟩

#print axioms avoid_faces
#print axioms exit_of_fixed
#print axioms clearing_flag
#print axioms clearing_edge
end Context
end FH.P84R

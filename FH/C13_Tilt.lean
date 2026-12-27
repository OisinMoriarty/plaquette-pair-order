/-
The common-window comparison needed for the torus has no skew field. Only the ordinary small tilt remains.
-/
import FH.C13_RefTail
import FH.C13_WeakY
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C13
open FH FH.HX.Cu FH.HX.Sh FH.BR Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v : Word} {d n k p : ℕ}

open FHG FHGR.U FHGR.U.W
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {s D C μ m g s₀ C17c CK Clow Cy u : ℝ} {j J i : ℕ} {y : FHG.Fld}

open FH.RiskC
variable [FHGR.U.Item3]

/-- The common stages of C.13, together with the zero-rate ordinary-field identity of C.12(b).
The rate, field size and exponent are specialized to G.16. -/
def CommonTilt (rk : FHG.RankRule) (M : FHG.Model) : Prop :=
  ∀ Cl > (0:ℝ), ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∃ t : Thr,
  ∀ Cy > (0:ℝ), ∃ d₀ : ℕ, ∀ q : Par, q.Ok F t → ∀ μ m (d : ℕ) (z : Fin 3 → ℝ),
  d₀ ≤ d → 1 ≤ (d:ℝ) → InI M F q d μ → FHG.Sub M q.ε μ m →
  FHG.n3 z ≤ Cy*(d:ℝ)^(-F.γ) →
  (∀ i < stop F q d, FHGR.U.LC rk M F q μ m i (wd F d) (q.Λ + 1) 1 Cl ∧
    FHGR.U.LC rk M F q μ m i 0 (q.Λ + 1) 1 Cl) →
  Delta ((d:ℝ)^(-(1:ℝ))/3) (M.pref F q μ (stop F q d) (FHG.Fld.of z) (wd F d))
    (M.pref F q μ (stop F q d) FHG.Fld.zero 0)

theorem tor_actual (c : C10yS rk M) (l : G_8S rk M) (sh : ShapesY M) (co : CommonTilt rk M)
    (hF : Adm3 F) (hτ : F.X.P₀.τ = M.τ) (s₀ : ℝ) (hCK : 0 < CK) :
    ∃ t : Thr, ∀ Cy > (0:ℝ), ∃ u₀ : ℝ, ∀ q : Par, q.Ok F t →
      ∀ μ m (d : ℕ) (z : Fin 3 → ℝ), u₀ ≤ d → FHG.n3 z ≤ Cy*(d:ℝ)^(-F.γ) →
      FHGR.U.Hyp9 rk M F q s₀ CK μ m d d →
      let Ψ := M.pref F q μ (Jd F q d) (FHG.Fld.of z) (wd F d)
      Weak q.ε₀ Ψ ∧ Delta ((d:ℝ)^(-(1:ℝ))/3 + (d:ℝ)^(-(1:ℝ))/3)
        Ψ (M.pref F q μ (stop F q d) FHG.Fld.zero 0) := by
  obtain ⟨Cl,cl,l⟩ := l
  obtain ⟨t1,l⟩ := l F hF hτ s₀
  obtain ⟨C,t2,c⟩ := c Cl cl F hF hτ
  obtain ⟨t3,sh⟩ := weak_y sh C F hF hτ
  obtain ⟨t4,co⟩ := co Cl cl F hF hτ
  obtain ⟨u,hu⟩ := eventually_atTop.1 (tails C hF zero_le_one)
  obtain ⟨m,hm⟩ := FHGR.big_ev hF.ok hCK one_pos 0
  refine ⟨(t1.sup t2).sup (t3.sup t4),fun Cy cy => ?_⟩
  obtain ⟨j,c⟩ := c Cy cy
  obtain ⟨k,co⟩ := co Cy cy
  refine ⟨max (max u (Real.exp 1)) (max m (max j k)),fun q hq μ ρ d z h0 hz h => ?_⟩
  simp only [max_le_iff] at h0
  have hr := R0_pos hq
  obtain ⟨hi,hs,hin⟩ := h.2
  have b := hm d (by exact_mod_cast h0.2.1)
  have d1 : 1 ≤ (d:ℝ) := by linarith [b.four]
  have d0 := (Nat.cast_nonneg (α:=ℝ) d)
  have d2 : 1 ≤ Real.log (2+(d:ℝ)) := (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [h0.1.2])
  have sj := stop_le hF hr d0 d2 (le_refl (d:ℝ))
  have g1 : wd F d ≤ 1 := by linarith [b.g1,b.w2]
  have g0 : 0 < wd F d := Real.exp_pos _
  have hg : FHGR.G11 F d (wd F d) := ⟨le_rfl,by linarith [b.w2,g0]⟩
  have lc := l q hq.left.left μ ρ d (wd F d) hi hs (.inl hg) (hin.mono b.lg)
  have l0 := l q hq.left.left μ ρ d 0 hi hs (.inr rfl) (hin.mono b.lg)
  have hc : ∀ i < Jd F q d, FHGR.C17 M F q C μ i (FHG.Fld.of z) (wd F d) := by
    intro i e
    refine c q hq.left.right μ ρ d i _ _ (by exact_mod_cast h0.2.2.1)
      hi hs hg e (by rw [FHGR.of_nm];exact hz) ?_
    exact fun k hk => lc k (hk.trans_lt e)
  refine ⟨sh q hq.right.left μ ρ d _ _ d1 hi hs g0.le g1 _ hc,?_⟩
  refine (hu d h0.1.1 q M μ _ _ _ hr sj (fun i e _ => hc i e)).trans ?_
  refine co q hq.right.right μ ρ d z (by exact_mod_cast h0.2.2.2) d1 hi hs hz ?_
  exact fun i e => ⟨lc i (e.trans_le sj),l0 i (e.trans_le sj)⟩

#print axioms tor_actual
end FH.C13

/-
FH.Sc7_Stages. At all side lengths, join the earlier stages covered by local comparisons to the later stages covered directly by C.17. Only the positive-rate comparison is needed.
-/
import FH.Tm7_Stages
import FH.W_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Sc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par} {rk : FHG.RankRule}
    {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {g : ℝ} {y : FHG.Fld} {Q : Box} {lam : Record}
open FHGR.U.W

theorem lift {C C' : ℝ} (hR : 0 ≤ FHG.Rj F q j) (e : C ≤ C')
    (h : FHGR.C17 M F q C μ j y g) : FHGR.C17 M F q C' μ j y g := by
  obtain ⟨β,m,a⟩ := h
  exact ⟨β,m,fun z S p => (a z S p).trans (by gcongr)⟩

theorem norm_of_stages [FHGR.U.Item3] (hf : FHGR.U.Adm3 F) (ht : F.X.P₀.τ = M.τ)
    (a : C10yS rk M) (Cl C₁₇ : ℝ) :
    ∃ t : FHG.Thr, ∀ Cy > 0, ∃ d₀ : ℕ, ∀ q : FHG.Par, q.Ok F t →
    ∀ s₀ CK μ m d g y j u, d₀ ≤ d →
    FHGR.U.X.Dat7 rk M F q s₀ C₁₇ CK Cl Cy μ m d g y j u →
    (∀ X x l, M.pref F q μ 0 y g X x l = 0) → Tm7.norm q.ε₀ (M.pref F q μ j y g) := by
  let H := max 1 Cl
  obtain ⟨C,t,e⟩ := a H (lt_of_lt_of_le one_pos (le_max_left ..)) F hf ht
  obtain ⟨t',r⟩ := HX.U.norm_of (M:=M) hf (max C C₁₇)
  refine ⟨t.sup t',?_⟩
  intro Cy hy
  obtain ⟨v,h⟩ := e Cy hy
  refine ⟨v,?_⟩
  intro q hq s₀ CK μ m d g y j u hd dat z
  have h₀ : 0 < q.R₀ := (Real.exp_pos _).trans_le (hq.r.trans hq.R.1)
  have R (i : ℕ) : 0 ≤ FHG.Rj F q i := h₀.le.trans (FHGR.Rj_ge hf.ok h₀.le _)
  refine r q hq.right μ j y g z ?_
  intro i hi
  rcases lt_or_ge (Real.log (2+u)^F.M₀) (FHG.Rj F q i) with l | l
  · exact lift (R i) (le_max_right ..) (dat.h_c17 i hi l).1
  refine lift (R i) (le_max_left ..) (h q hq.left μ m d i g y hd dat.h_i dat.h_sub
    dat.h_g11 (hi.trans_le dat.h_j) dat.h_y ?_)
  intro k hk
  have small : FHG.Rj F q k ≤ FHG.Rj F q i := by
    unfold FHG.Rj
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hf.ok.s.2.1.le hk) h₀.le
  exact FHGR.U.LC.mono (R k) (dat.h_lc k (hk.trans_lt hi) (small.trans l)).1 (le_max_right 1 Cl)

#print axioms norm_of_stages
end FH.Sc7

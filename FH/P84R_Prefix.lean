/-
The available interval in Rules10 ends at L/2. All earlier zero-rate LC
and C17 inputs fit in this interval. No enlarged slope window or
SPr assumption is needed to compare the two reference prefixes.
-/
import FH.P84R_Parameters
import FH.RCB_All
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model Jd Rj prm Pref InI Sub Fld)
open FHGR.U FHGR.U.W
variable [Item3] {M : Model} {rk : FHG.RankRule}

def Tails (rk : FHG.RankRule) (M : Model) : Prop :=
  ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr, ∀ q : Par, q.Ok F t →
    ∀ μ m (b L : ℕ), Room F q b L → InI M F q L μ → Sub M q.ε μ m →
      Inp rk M F q s₀ μ m (L/2) → ∀ s, 3/2*q.Df ≤ s → s ≤ L →
      FH.T.TailLe (Pref M F q μ L) (Pref M F q μ s) s (1/100)

theorem tails (h0 : LC0S rk M) (h10 : C10zS rk M) (hc : C11preS rk M) :
    Tails rk M := by
  obtain ⟨Cl,hCl,h0⟩ := h0
  intro F hF hτ s₀
  obtain ⟨t1,h0⟩ := h0 F hF hτ s₀
  obtain ⟨C17c,t2,h10⟩ := h10 Cl hCl F hF hτ
  obtain ⟨t3,hc⟩ := hc Cl hCl F hF hτ
  obtain ⟨S0,S1,hS⟩ := stage_sum (C:=C17c) (ν:=F.νt) (ρ:=F.rh) (a:=F.M)
    hF.s.1 hF.s.2.1 (by linarith [hF.s.2.2.2.1])
  refine ⟨((t1.sup t2).sup t3).sup ⟨S0,fun _ _ _ _ => 0,1,one_pos⟩,?_⟩
  intro q hq μ m b L h i u v s lo hi
  have L1 : 1 ≤ (L:ℝ) := by exact_mod_cast (by have := h.L2;omega : 1 ≤ L)
  have lc := lc_all h0 hq.left.left.left L1 i u (v.mono h.log_le)
  have R0 : 0 < q.R₀ := (Real.exp_pos _).trans_le (hq.r.trans hq.R.1)
  have pot : ∀ J ≤ Jd F q L, FHGR.U.PotOkM q.ε₀ (M.pref F q μ J Fld.zero 0) :=
    fun J hJ => hc _ hq.left.right μ m L J L1 i u hJ fun k hk => lc k (hk.trans_le hJ)
  have inc : ∀ k < Jd F q L, FHGR.C17 M F q C17c μ k Fld.zero 0 :=
    fun k hk => h10 q hq.left.left.right μ m L k 0 L1 i u le_rfl zero_le_one
      fun j hj => lc j (hj.trans_lt hk)
  have d : S0 ≤ q.Df := hq.right.Df.1
  have j := Jd_mono hF.ok R0 (by linarith) hi
  obtain ⟨n,hn⟩ := Nat.exists_eq_add_of_le j
  have w := stages_tail (q:=q) (μ:=μ) (e:=q.ε₀) (j0:=Jd F q s) hF.ok R0 hS n
    (by rw [← hn];exact inc) (by rw [← hn];exact pot)
    (show S0 ≤ s by linarith) (by linarith) (Rj_mem hF.ok R0 s).le
  rw [← hn] at w
  exact w

section Model
variable {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

theorem tails_model (hD : D.Good) (hp : FHGR.Pbd M₀)
    (hc : C10T (FH.T.pull rank) M₀) (hs : PrefS M₀) : Tails (FH.T.pull rank) M₀ := by
  have z := c10z_of hc
  have p := FH.P.modelP_Ok hD (FH.R6.prefB D base cst)
  exact tails (cleared_lc0 p FH.RiskC.canonical hp z (c11_of z hs)) z (c11_of z hs)

end Model
#print axioms tails
#print axioms tails_model
end FH.P84R

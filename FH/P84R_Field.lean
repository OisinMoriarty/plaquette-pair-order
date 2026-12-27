/-
The field rules of R8_All follows from two statements about the actual
model, one for a single local cut of the torus and one for the bare
integral of a terminal state. Everything else is discharged here.
-/
import FH.P84R_Split2
import FH.O87_State
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model prm Pref InI Sub)
open FHGR.U FHGR.U.W
open FH.T (pull)
variable [Item3] {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

/-- The premises of the field at one scale, for the actual rank. -/
structure AtScale (M : Model) (F : Fix3) (q : Par) (s₀ c μ m : ℝ) (b L J : ℕ) : Prop where
  even : Even L
  per : 2*L ∣ J
  pos : 0 < J
  inI : InI M F q L μ
  sub : Sub M q.ε μ m
  inp : FHGR.U.Inp (pull rank) M F q s₀ μ m (L/2)
  f19 : FHGR.U.F19At (pull rank) M F q μ m c (FHGR.ellOf b L)
  pot : FHGR.U.PotOkM q.ε₀ (Pref M F q μ L)

abbrev actual (M : Model) (F : Fix3) (q : Par) (μ m : ℝ) (b L J : ℕ) : World :=
  concrete M F q μ m b L J fun _ => True

/-- Open statement one: the two single-cube comparisons on the torus. -/
def CutStep (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ b : ℕ, 2*b₀ ∣ b → 0 < b → ∀ q : Par, ∀ c > 0, ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L →
    AtScale M F { q with ε := ε } s₀ c μ m b L J →
    Stage.Cuts (actual M F { q with ε := ε } μ m b L J)

/-- Open statement two: the bare torus integral of a terminal state factors. -/
def SplitStep (M : Model) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = M.τ → ∀ s₀ : ℝ, ∃ t : Thr,
  ∀ b : ℕ, 2*b₀ ∣ b → 0 < b → ∀ q : Par, ∀ c > 0, ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∃ L0 : ℕ,
  ∀ ε, Par.Ok F t { q with ε := ε } → ∀ μ m (L J : ℕ), L0 ≤ L →
    AtScale M F { q with ε := ε } s₀ c μ m b L J →
    ∀ a : Stage (actual M F { q with ε := ε } μ m b L J), a.state.Terminal → 1 ≤ a.f →
    ∀ p : Pick (prm M F { q with ε := ε } μ m) L J (FHGR.ellOf b L)
        (radius b L F.X.P₀.K) a.R,
      ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∃ (v : Schedule p δ) (G : FHG.Graph), a.Splits p δ v C₃ G

theorem rules_of_steps (hD : D.Good) (hp : FHGR.Pbd M₀)
    (hc : C10T (pull rank) M₀) (hs : PrefS M₀)
    (cut : CutStep M₀) (split : SplitStep M₀) :
    FH.O87.StateRules (pull (FH.W.rkF (K.rkK b₀))) M₀ := by
  obtain ⟨Cp,Cp0,prep⟩ := prepare_model hD hp hc hs
  intro F hF hτ s₀
  obtain ⟨t1,h1⟩ := prep F hF hτ s₀
  obtain ⟨t2,h2⟩ := cut F hF hτ s₀
  obtain ⟨t3,h3⟩ := split F hF hτ s₀
  refine ⟨t1.sup (t2.sup t3),fun b hb bp q c hc0 => ?_⟩
  obtain ⟨L1,k1⟩ := h1 b bp q
  obtain ⟨L2,k2⟩ := h2 b hb bp q c hc0
  obtain ⟨C₃,c3,L3,k3⟩ := h3 b hb bp q c hc0
  let B := 3*(edgeCost b+C₃+|boardCost F.X.P₀.τ (2*(M₀).cμ) b|)
  have B0 : 0 ≤ B := by have := edgeCost_nonneg b; positivity
  have K0 : 0 < F.X.P₀.K := by have := hF.ok.x.kk.2.1; omega
  refine ⟨constant b Cp F.X.C₂ B,?_,gain F.X.P₀.K c,gain_pos hc0 K0,max L1 (max L2 L3),?_⟩
  · have b0 : 0 ≤ perSlab b Cp F.X.C₂ := by unfold perSlab; positivity
    unfold constant
    linarith
  intro ε hε μ m L J hL hE hd hJ hI hS hi hf hΦ P Φ Fu G Fl hG hFl
  obtain ⟨l1,hL⟩ := max_le_iff.mp hL
  obtain ⟨l2,l3⟩ := max_le_iff.mp hL
  have at_ : AtScale M₀ F { q with ε := ε } s₀ c μ m b L J := ⟨hE,hd,hJ,hI,hS,hi,hf,hΦ⟩
  have pr := k1 ε hε.left μ m c L J l1 hJ hI hS hi hf hΦ
  let w := actual M₀ F { q with ε := ε } μ m b L J
  have sc := pr.scales fun _ => True
  have ra := pr.rates (V:=fun _ => True) hb hΦ
  have big := pr.localF.large
  have lj : L ≤ J := Nat.le_of_dvd hJ (dvd_trans (dvd_mul_left L 2) hd)
  have wide : 8*w.ρ ≤ w.L := by
    have k : 256 ≤ (F.X.P₀.K:ℝ) := by exact_mod_cast hF.ok.x.kk.2.1
    have hh := pr.room.high
    have ls : 0 ≤ (L:ℝ) := Nat.cast_nonneg _
    change 8*(side b L/(2*(F.X.P₀.K:ℝ))) ≤ (L:ℝ)
    rw [mul_div_assoc',div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left k ls]
  exact Stage.close (q:=w) (Fu:=w.free) sc (pr.finite _) (k2 ε hε.right.left μ m L J l2 at_)
    rfl big wide (by exact_mod_cast lj) (fun a t n => by
      obtain ⟨p⟩ := pr.selection hd hJ a.state n
      obtain ⟨δ,d0,d1,v,G',s⟩ := k3 ε hε.right.right μ m L J l3 at_ a t n p
      have x := hF.ok.x
      have σ0 : 0 ≤ F.X.P₀.σ := x.g11.1.le
      have γ0 : 0 ≤ F.X.P₀.γ := by linarith [x.g12.2.2,x.g11.2.2.2.2.1]
      exact a.terminal (Cp:=Cp) v bp n pr.pressure γ0 x.g2 σ0 hc0.le
        (a.raw_of_split v t bp d0 d1 sc ra pr.retained_low σ0 c3 s)) hG trivial hFl

#print axioms rules_of_steps
end FH.P84R

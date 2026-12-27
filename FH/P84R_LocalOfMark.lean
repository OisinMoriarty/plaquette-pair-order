/-
`MarkStep` gives `LocalStep` for the actual prefix: all the other fields of `Stage.Local` are
proved for the graph and the tests of P84R_SlabDef.
-/
import FH.P84R_Load
import FH.P84R_CutStep
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model prm Pref InI Sub)
open FHGR.U FHGR.U.W
open FH.T (pull)
variable {ℓ : ℕ} {q : World} {δ C : ℝ}

/-- everything in `Stage.Local` but the lateral opening -/
theorem Stage.local_of (a : Stage q) (p : Pick q.P q.L q.J ℓ q.ρ a.R) (t : a.state.Terminal)
    (hΛ : 0 ≤ q.Λ) (r0 : 1024 ≤ q.r₀) (top : 8*q.rm ≤ q.L) (big : 1024*(q.P.K:ℝ) ≤ q.ρ)
    (d0 : 0 < δ) (d1 : δ < 1)
    (mark : ∀ j ∈ p.marks δ, a.V p δ (a.slabTest p δ) j (j+1) ≤
      expW (C*(q.L:ℝ)^2) * a.block p δ (a.slabGraph p δ) j) :
    a.Local p δ C (a.slabGraph p δ) (a.slabTest p δ) :=
  ⟨fun _ => le_rfl,fun _ h => a.slab_ok p h,a.slab_meas p δ,a.slab_one p hΛ,
    fun _ _ _ _ _ g x => a.slab_load p t hΛ r0 top big d0 d1 g x,mark⟩

section Actual
variable [Item3] {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

theorem local_of_mark (hD : D.Good) (hp : FHGR.Pbd M₀) (hc : C10T (pull rank) M₀) (hs : PrefS M₀)
    (mark : MarkStep M₀) : LocalStep M₀ := by
  obtain ⟨Cp,_,prep⟩ := prepare_model hD hp hc hs
  intro F hF hτ s₀
  obtain ⟨t,h⟩ := prep F hF hτ s₀
  obtain ⟨u,mark⟩ := mark F hF hτ s₀
  let t' : Thr := ⟨1024*F.X.P₀.K,fun _ _ _ _ => 1,1,one_pos⟩
  refine ⟨(t.sup t').sup u,fun b hb bp q c c0 => ?_⟩
  obtain ⟨L0,h⟩ := h b bp q
  obtain ⟨C,hC,L1,mark⟩ := mark b hb bp q c c0
  refine ⟨C,hC,max L0 L1,fun ε hε μ m L J hL hA a ter n src p => ?_⟩
  have pr := h ε hε.left.left μ m c L J ((le_max_left _ _).trans hL) hA.pos hA.inI hA.sub hA.inp
    hA.f19 hA.pot
  have hq := hε.left
  have big : 1024*(F.X.P₀.K:ℝ) ≤ q.Df := hq.right.Df.1
  have k : 256 ≤ (F.X.P₀.K:ℝ) := by exact_mod_cast hF.ok.x.kk.2.1
  have fd := pr.localF
  have r0 : 1024 ≤ q.r₀ := fd.large
  have sc := pr.scales fun _ => True
  have low : (1024:ℝ)*F.X.P₀.K ≤ (actual M₀ F { q with ε := ε } μ m b L J).ρ := by
    have := sc.hi
    refine le_trans ?_ this
    change 1024*(F.X.P₀.K:ℝ) ≤ 3/2*q.Df
    linarith
  obtain ⟨δ,d0,d1,sf,mk⟩ := mark ε hε.right μ m L J ((le_max_right _ _).trans hL) hA a ter n src p
  have hΛ : (0:ℝ) ≤ q.Λ := by
    have h := hq.left.Λ
    exact le_trans (by have : (0:ℝ) ≤ q.Df := by linarith [k]
                       positivity) h
  have top : 8*(actual M₀ F { q with ε := ε } μ m b L J).rm ≤ L := by
    have g := p.grid.high
    have s := p.grid.scale
    have h1 := sc.rhi
    change 2*(F.X.P₀.K:ℝ)*(actual M₀ F { q with ε := ε } μ m b L J).ρ = _ at s
    change (F.X.P₀.K:ℝ)*(actual M₀ F { q with ε := ε } μ m b L J).rm ≤ _ at h1
    have L0 : (0:ℝ) ≤ L := Nat.cast_nonneg _
    rcases le_or_gt (actual M₀ F { q with ε := ε } μ m b L J).rm 0 with n|n
    · linarith
    · nlinarith
  exact ⟨δ,d0,d1,sf,_,_,a.local_of p ter hΛ r0 top low d0 d1 mk⟩

/-- The field from the lateral opening of one marked slab and the inputs of the induction. -/
theorem rules_of_markStep (hD : D.Good) (hp : FHGR.Pbd M₀) (hc : C10T (pull rank) M₀)
    (hs : PrefS M₀) (mark : MarkStep M₀) :
    FH.O87.StateRules (pull (FH.W.rkF (K.rkK b₀))) M₀ :=
  rules_of_slabs hD hp hc hs (local_of_mark hD hp hc hs mark)

#print axioms Stage.local_of
#print axioms local_of_mark
#print axioms rules_of_markStep
end Actual
end FH.P84R

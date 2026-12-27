/-
Uniform parameter choice for the actual model. Every result in Prepared
comes from hypotheses already present upstream of Rules10. The local
analytic estimates are independent of the predicate on intermediate
networks. They are available before choosing the terminal loss constant.
-/
import FH.P84R_Cubes
import FH.P84A_Step1
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Thr Model Jd Rj prm Pref InI Sub Fld)
open FHGR.U FHGR.U.W
open FH.T (pull)
variable [Item3] {D : HI.Local} {base : PA.SBas D} {cst : PA.CstF}
local notation "M₀" => FH.P.modelP D (FH.R6.prefB D base cst)

def World.free (w : World) := P84A.Fu w.P w.Φ w.L

structure Prepared (M : Model) (F : Fix3) (q : Par) (μ m c Cp : ℝ) (b L J : ℕ) : Prop where
  room : Room F q b L
  pressure : |(prm M F q μ m).p| ≤ Cp
  localF : RiskC.Fund rank F (2*M.cμ) F.X.C4 (actualCase M F q μ m b L)
  localP : ∀ v, Cubes (concrete M F q μ m b L J v) (side b L) F.X.C₂ c
  scales : ∀ v, Scales (concrete M F q μ m b L J v)
  finite : ∀ v, (concrete M F q μ m b L J v).finite
  slab : ∀ C, 44 ≤ C →
    let P := prm M F q μ m
    let Φ := Pref M F q μ L
    FHGR.Slab (fun j => FHG.Zper P 0 Fld.zero Φ L j) L C (P84A.Fu P Φ L)

theorem prepare_model (hD : D.Good) (hp : FHGR.Pbd M₀)
    (hc : C10T (pull rank) M₀) (hs : PrefS M₀) :
    ∃ Cp > 0, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = (M₀).τ → ∀ s₀ : ℝ, ∃ t : Thr,
      ∀ b : ℕ, 0 < b → ∀ q : Par, ∃ L0 : ℕ, ∀ ε, Par.Ok F t { q with ε := ε } →
      ∀ μ m c (L J : ℕ), L0 ≤ L → 0 < J → InI M₀ F q L μ → Sub M₀ ε μ m →
      Inp (pull rank) M₀ F { q with ε := ε } s₀ μ m (L/2) →
      F19At (pull rank) M₀ F { q with ε := ε } μ m c (side b L) →
      FHGR.U.PotOkM q.ε₀ (Pref M₀ F { q with ε := ε } μ L) →
      Prepared M₀ F { q with ε := ε } μ m c Cp b L J := by
  have tl := tails_model hD hp hc hs
  obtain ⟨Cp,hCp,hp⟩ := hp
  refine ⟨Cp,hCp,fun F hF hτ s₀ => ?_⟩
  obtain ⟨t1,ht1⟩ := tl F hF hτ s₀
  obtain ⟨t2,ht2⟩ := hp F hF.ok hτ
  obtain ⟨t3,ht3⟩ := RiskC.threshold M₀ hF.ok s₀ F.X.C4
  obtain ⟨t4,ht4⟩ := finite_model hD (FH.R6.prefB D base cst)
  refine ⟨((t1.sup t2).sup (t3.sup t4)).sup (initThreshold F), fun b hb q => ?_⟩
  obtain ⟨L0,hL0⟩ := eventually_atTop.mp (room_late hF.ok q hb)
  refine ⟨L0, fun ε k μ m c L J hL hJ i sub loc f19 Φ => ?_⟩
  let q' := { q with ε := ε }
  have a := (hL0 L hL).update ε
  have l : 1 ≤ (L:ℝ) := by exact_mod_cast (by have := a.L2;omega : 1 ≤ L)
  have w := ht1 q' k.left.left.left μ m b L a i sub loc
  have p := FH.P.modelP_Ok hD (FH.R6.prefB D base cst)
  exact ⟨a,ht2 q' k.left.left.right L μ m l i,
    fund p hF.ok k (ht3 q' k.left.right.left) a i loc Φ w,
    fun _ => cubes hF.ok k.Df.2 a loc f19 w,
    a.scale hF.ok k.right Φ m J,
    ht4 F hF q' k.left.right.right μ m b L J a.L2 hJ i sub Φ,
    fun _ d => P84A.slab_model a.L2 Φ d m⟩

#print axioms prepare_model
end FH.P84R

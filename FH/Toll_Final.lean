/-
Toll, part 5 (S5). SimplePath.TestBridge from D.Good, CstB6, CstLC, ccl ≤ 1/2 and the one open
proposition NeedCompare. The chart hypothesis is FH.CT.cht. The thresholds for 3000 ≤ R₀, Axis.Ready,
Inv and |μ| ≤ 1 are inside t. ccl ≤ 1/2 holds for Price.spare cst; CstLC alone gives only ccl ≤ 1,
which leaves no room for the reserve 1/10 of NP.Rim.sliced.
-/
import FH.Toll_Rate
import FH.CT_Chart
open MeasureTheory FH.C FH.PA FH.R6 FH.R6.CN FH.HI
open FHG hiding Fld C17
noncomputable section
namespace FH.RiskH.NP.Toll
open Classical
open FHGR.U (Adm3)
open FH.RiskH.Tests (Scales)
open FH.RiskH.Price (spare)
variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule} {t1 : Fix3 → Thr}

theorem facts_of (hD : D.Good) (b : SBas D) (hc : CstB6 FH.R6.CN.C40 D cst t1)
    (half : ∀ F, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t1 F) → (cq cst F q).ccl ≤ 1/2) :
    ∃ t : Fix3 → Thr, ∀ A > 0, ∀ rk F, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
      (q.Λ + 2 ≤ (cq cst F q).Ccl ∧ (cq cst F q).ccl ≤ 1 ∧ F.X.P₀.K ≤ (cq cst F q).K) →
      ∀ μ m S g, 1 ≤ S → InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m →
        0 ≤ g → g ≤ 1 → Facts ⟨D,b,cst,F,q,μ,m,g,A,rk⟩ := by
  obtain ⟨t3,h3⟩ := FH.CT.cht hD b cst
  obtain ⟨tv,hs⟩ := Window.scope hD hc h3
  obtain ⟨Cv,hv,h1⟩ := hc
  have ax (F : Fix3) : ∃ t : Thr, F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F t → ∀ μ : ℝ, |μ| ≤ 1 →
      ∀ m : ℝ, Axis.Ready b cst F q μ m := by
    by_cases h : F.X.P₀.τ = D.τ
    · obtain ⟨t,ht⟩ := Axis.eventually_ready b cst F hD h
      exact ⟨t,fun _ => ht⟩
    · exact ⟨tv F,fun h' => absurd h' h⟩
  choose ta ax using ax
  let R : Cst → ℝ := fun c => if h : c.Ok ∧ 256 ≤ c.Cv then (FH.TT.inv_of c h.1 h.2).choose else 0
  refine ⟨fun F => ((tv F).sup (t1 F)).sup ((ta F).sup
    ⟨2,fun f l r e => max 3000 (R (cst F f l r e)),1,one_pos⟩),?_⟩
  intro A hA rk F hF hτ q hq hcl μ m S g hS hI hsμ g0 g1
  obtain ⟨valid,sc⟩ := hs A hA rk F hF hτ q hq.left.left hcl μ m S g hS hI hsμ g0 g1
  obtain ⟨C4,-,h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨ok,cv,-⟩,-⟩,-⟩ := h1 q hq.left.right
  have big : max 3000 (R (cq cst F q)) ≤ q.R₀ := hq.right.right.R.2
  have R3 : 3000 ≤ q.R₀ := (le_max_left _ _).trans big
  have hR := (le_max_right _ _).trans big
  have hg : (cq cst F q).Ok ∧ 256 ≤ (cq cst F q).Cv := ⟨ok,by rw [cv]; exact hv⟩
  have eR : R (cq cst F q) = (FH.TT.inv_of _ hg.1 hg.2).choose := dif_pos hg
  rw [eR] at hR
  have mu : |μ| ≤ 1 := FH.HX.U.mu_small (D:=D) (pref:=prefB D b cst) hF.ok one_pos
    (show 2 / (1:ℝ) ≤ 2 by norm_num) hq.right.right hS hI
  have axis := ax F hτ q hq.right.left μ mu m
  let s : Data := ⟨D,b,cst,F,q,μ,m,g,A,rk⟩
  have inv := (FH.TT.inv_of _ hg.1 hg.2).choose_spec s rfl hD hq.e.1 hR
  exact ⟨valid,sc,half F hF hτ q hq.left.right,R3,axis,inv,
    FH.TT.need_data (s:=s) hD R3 axis inv,g1⟩

theorem test_of_need (hD : D.Good) (hc : CstB6 FH.R6.CN.C40 D cst t1)
    (half : ∀ F, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t1 F) → (cq cst F q).ccl ≤ 1/2)
    (u : NeedCompare D b cst rk) : ∃ t, SimplePath.TestBridge D b cst rk t := by
  obtain ⟨tf,hf⟩ := facts_of hD b hc half
  obtain ⟨N,tn,hn⟩ := u
  refine ⟨fun F => ((tf F).sup (tn F)).sup ⟨0,fun _ _ _ _ => F.rh ^ N,1,one_pos⟩,?_⟩
  intro A hA F hF hτ q hq hcl μ m S i g hS hI hsμ g0 g1 d J _ _ hor ed eJ hd hJ hLC k hk
  let s : Data := ⟨D,b,cst,F,q,μ,m,g,A,rk⟩
  have f : Facts s := hf A hA rk F hF hτ q hq.left.left hcl μ m S g hS hI hsμ g0 g1
  have hv := f.valid
  have hp : s.Period i d J := ⟨ed,eJ,by rw [hv.he]; exact hd,by rw [hv.he]; exact hJ⟩
  have out : NP.Rim.Outside true N s := by
    intro j h1 h2 h3 lc prev p L _ _ a hq'
    exact sliced_of hD f hq' prev (lc j le_rfl)
      (hn A hA F hF hτ q hq.left.right μ m S g hS hI hsμ f j h1 h2 h3 lc prev)
  have good := NP.Rim.stages (k:=k) hD hv f.scales f.half hq.right.R.2 hF.ok.s.2.1.le
    (fun j hj => hLC j (hj.trans hk)) out
  exact (General.cover s.g d J s.P hor).c12.mp (good d J hor (hp.lower hv hk)).C12

/-- For the constants with spare flag allowance, from CstB6 and CstLC of the given constants. -/
theorem test_of_need_spare (hD : D.Good) (hc : CstB6 FH.R6.CN.C40 D cst t1)
    (hl : FH.CN.CstLC D cst t1) (u : NeedCompare D b (spare cst) rk) :
    ∃ t, SimplePath.TestBridge D b (spare cst) rk t := by
  obtain ⟨hc',_,hm⟩ := Price.joint cst hc hl
  exact test_of_need hD hc' hm u

end FH.RiskH.NP.Toll
#print axioms FH.RiskH.NP.Toll.test_of_need
#print axioms FH.RiskH.NP.Toll.test_of_need_spare

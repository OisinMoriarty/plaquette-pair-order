/-
Uniform paired-construction threshold from the same-rate estimates
on the retained histories.
-/
import FH.Clip_NP_Cycle_Path
import FH.Clip_NP_Inset_Bridge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Cycle
open FH.C Classical FH.CY FH.RiskH.NP.Part
open FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (CstLC)
open FH.R6.CN (thin)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
variable [FHGR.U.Item3] {D₀ : Local} {b : SBas D₀} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {q : Par} {Cl μ m S g H u χ t p : ℝ} {i j n : ℕ}
  {t1 t4 : Fix3 → Thr} {f : FHG.Fld}

structure Path (rk : FHG.RankRule) {D₀ : Local} (b : SBas D₀) (cst : CstF) (Cl : ℝ)
    (F : Fix3) (q : Par) : Prop where
  ready : Prepared (Cl+1) (cq cst F q) q.R₀
  radius : ∀ i, (cq cst F q).Rj q.R₀ i = FHG.Rj F q i
  cheap : ∀ μ m S, 1 ≤ S → InI (source b cst) F q S μ → FHG.Sub (source b cst) q.ε μ m →
    cC2 (Pm' D₀ F q μ m) ≤ (cq cst F q).Cn
  path : ∀ (μ m S : ℝ) (i : ℕ) g, 1 ≤ S → InI (source b cst) F q S μ →
    FHG.Sub (source b cst) q.ε μ m → 0 ≤ g → g ≤ 1 →
    (∀ j ≤ i, Assured rk (source b cst) F q Cl μ m g j) →
    ∀ n : ℕ, ∀ [NeZero n], Even n → 200 * FHG.Rj F q i ≤ n →
    ∀ f : FHG.Fld, ‖FH.W.cx f‖ ≤ (thin (cq cst F q) (Cl+1)).del q.R₀ (i+1) →
    let P := Pm' D₀ F q μ m
    let c := cq cst F q
    let F₀ := famC (F0B b q.ε P f.hor n n c.κ g)
    let T := General.chosen g n n
    let M := pmC n n P f.hor
    let s := stage c q.R₀ (fam T F₀) i
    Single (base g n n P f.hor) (envelope n) (mGB n n) (moves M T KiB)
      (Spn (M:=M) F₀) (agrees M T agB) (thin c (Cl+1)) R6.c5 q.R₀ i (FH.W.cx f) s.1 s.2 ∧
      Inset.ULocal T agB (stage c q.R₀ F₀ (i+1)).1

set_option maxHeartbeats 2500000 in
theorem bridge (hD : D₀.Good) (h1 : CstB6 R6.CN.C40 D₀ cst t1)
    (hLC : CstLC D₀ cst t1) (h4 : SimplePath.Paired D₀ b cst rk t4)
    (hCl : 0 < Cl) (hF : Adm3 F) (hτ : F.X.P₀.τ = D₀.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t → Path rk b cst Cl F q := by
  obtain ⟨t2,h2⟩ := R6.inpC (b:=b) hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,h4',h1⟩ := h1 F hF hτ
  obtain ⟨e1,e1p,hs⟩ := cheap (b:=b) (cst:=cst) hD hF hτ
  refine ⟨(((t1 F).sup (t2 F)).sup (t4 F)).sup
    ⟨0,fun a l r e => minimum (Cl+1) (cst F a l r e),e1,e1p⟩, fun q hq => ?_⟩
  obtain ⟨⟨⟨c1,c2,c3⟩,eq,_,_,_,_⟩,cn⟩ := h1 q hq.left.left.left
  set c := cq cst F q
  have c4 : 69984*c.Cv^2 ≤ c.C4 := by rw [c2,c3];exact h4'
  have r := prepare (A:=Cl+1) (by positivity) c1 c4 hq.right.R.2
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by unfold Cst.Rj FHG.Rj;rw [eq]
  refine ⟨r,eR,fun μ m S hS hi hsu => (hs hq hq.right.e.2.2.2 μ m S hS hi hsu).trans cn,?_⟩
  intro μ m S i g hS hi hsu g0 g1 hl n _ ed hn f hy
  obtain ⟨md,inp⟩ := h2 F hF hτ q hq.left.left.left hq.left.left.right
    μ m S i g hS hi hsu g0 g1 n n f.hor ed ed hn hn
  have lcp := h4 Cl hCl F hF hτ q hq.left.right (hLC F hF hτ q hq.left.left.left)
    μ m S i g hS hi hsu g0 g1 n n f.hor ed ed hn hn (fun l h => FH.R5.lc2_of (hl l h))
  let P := Pm' D₀ F q μ m
  have per : 200*c.Rj q.R₀ i ≤ (pmC n n P f.hor).per := by
    change _ ≤ min (n:ℝ) (n:ℝ)
    rwa [eR,min_self]
  have ncard : (Fintype.card (pmC n n P f.hor).Cell:ℝ) ≤ 4*(n:ℝ)^3 := by
    show (Fintype.card ((Pl n × Fin n) × Option (Fin 3)):ℝ) ≤ _
    simp only [Pl,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
    push_cast
    exact le_of_eq (by ring)
  let m₀ := FH.CY.model n n P f.hor
  let F₀ := famC (F0B b q.ε P f.hor n n c.κ g)
  have v : Input m₀ (General.chosen g n n) (General.good g) (mGB n n) KiB agB (Cl+1) c q.R₀ F₀ i :=
    ⟨r,General.cover _ _ _ _ _,General.localK _ _ _ false,Inset.localizer _ _ _ false,md,inp,
      fun X G h => R6.spn_bal hD b q.ε P f.hor c.κ g X G h,per,lcp⟩
  exact ⟨v.single hy (by rw [eR]; linarith [Nat.cast_nonneg (α:=ℝ) n]) ncard,
    (v.reads le_rfl).1⟩

#print axioms bridge
end FH.RiskH.NP.Cycle

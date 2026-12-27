/-
The actual rectangular spacetime regime. The threshold is independent
of the volume, stage count, trial histories and closed-cell observation
times. Only the preceding zero-rate local estimates are consumed.
-/
import FH.C86P_Trials
import FH.CY_PrepareBridge

open MeasureTheory FH.C FH.PA FH.PB FH.R6 FH.HI FH.C13
open FH.CN (LCbrS CstLC)
open FHGR.U (Adm3)
open FHG (Fix3 Par Thr InI)
noncomputable section
namespace FH.C86P.Physical
open Classical

theorem volume (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] :
    (Fintype.card (pmC d J P hor).Cell : ℝ) ≤ 4*((d:ℝ)+J)^3 := by
  change (Fintype.card ((Pl d × Fin J) × Option (Fin 3)) : ℝ) ≤ _
  simp only [Pl,Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  push_cast
  calc
    _ ≤ ((((d:ℝ)+J) * (d+J)) * (d+J)) * (3+1) := by
      gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) d,Nat.cast_nonneg (α := ℝ) J]
    _ = _ := by ring

/-- Earlier data at each zero-rate stage, including the moment estimate,
lower price, sampling law, support bounds and pointwise geometry. -/
def Earlier {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool)
    (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ A : ℝ) (N : ℕ) : Prop :=
  let F₀ := famC (F0B b ε P hor d J c.κ 0)
  ∀ i < N, CY.Single (CY.model d J P hor) (CY.envelope ((d:ℝ)+J))
    (mGB d J) KiB (Spn F₀) agB (R6.CN.thin c A) R6.c5 R₀ i 0
    (stage c R₀ F₀ i).1 (stage c R₀ F₀ i).2

theorem Earlier.regular {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
    {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}
    (h : Earlier b ε P hor d J c R₀ A N) :
    Cube.Regular c R₀ (famC (F0B b ε P hor d J c.κ 0)) N :=
  fun i hi => Cube.standard (c := R6.CN.thin c A) (h i hi)

variable [FHGR.U.Item3] {D : Local} {b : SBas D} {cst : CstF} {rk : FHG.RankRule}
  {F : Fix3} {Cl : ℝ} {t1 t4 : Fix3 → Thr}

set_option maxHeartbeats 2600000 in
theorem region (hD : D.Good) (h1 : CstB6 R6.CN.C40 D cst t1)
    (hLC : CstLC D cst t1) (h4 : LCbrS D b cst rk t4)
    (hCl : 0 < Cl) (hF : Adm3 F) (hτ : F.X.P₀.τ = D.τ) :
    ∃ t : Thr, ∀ q : Par, q.Ok F t →
      ∀ (μ m S : ℝ) (N d J : ℕ) [NeZero d] [NeZero J] (hor : Bool),
      1 ≤ S → InI (CY.source b cst) F q S μ → FHG.Sub (CY.source b cst) q.ε μ m →
      Even d → Even J →
      (∀ i < N, 200 * FHG.Rj F q i ≤ d ∧ 200 * FHG.Rj F q i ≤ J) →
      (∀ i < N, CY.Assured rk (CY.source b cst) F q Cl μ m 0 i) →
      let P := Pm' D F q μ m
      let c := cq cst F q
      Earlier b q.ε P hor d J c q.R₀ (Cl+1) N := by
  obtain ⟨t2,h2⟩ := R6.inpC (b := b) hD h1 FH.SY.kerJ FH.SY.admJ
  obtain ⟨Cv,_,h1⟩ := h1
  obtain ⟨C4,h4',h1⟩ := h1 F hF hτ
  refine ⟨(((t1 F).sup (t2 F)).sup (t4 F)).sup
    ⟨0,fun a l r e => CY.minimum (Cl+1) (cst F a l r e),1,zero_lt_one⟩, ?_⟩
  intro q hq μ m S N d J _ _ hor hS hi hs ed eJ hsize hl P c i hi'
  obtain ⟨⟨⟨c1,c2,c3⟩,eq,_,_,_,_⟩,_⟩ := h1 q hq.left.left.left
  have c4 : 69984*c.Cv^2 ≤ c.C4 := by rw [c2,c3]; exact h4'
  have r := CY.prepare (A:=Cl+1) (c:=c) (by positivity) c1 c4 hq.right.R.2
  have eR : c.Rj q.R₀ i = FHG.Rj F q i := by unfold Cst.Rj FHG.Rj; rw [eq]
  obtain ⟨hd,hJ⟩ := hsize i hi'
  obtain ⟨md,inp⟩ := h2 F hF hτ q hq.left.left.left hq.left.left.right
    μ m S i 0 hS hi hs le_rfl zero_le_one d J hor ed eJ hd hJ
  have lk := h4 Cl hCl F hF hτ q hq.left.right (hLC F hF hτ q hq.left.left.left)
    μ m S i 0 hS hi hs le_rfl zero_le_one d J hor ed eJ hd hJ
    (fun l h => FH.R5.lc2_of (hl l (h.trans_lt hi')))
  have per : 200*c.Rj q.R₀ i ≤ (pmC d J P hor).per := by
    change _ ≤ min (d:ℝ) (J:ℝ)
    rw [eR]
    exact le_min hd hJ
  have hy : ‖(0 : C.Fld)‖ ≤ (R6.CN.thin c (Cl+1)).del q.R₀ (i+1) := by
    rw [← R6.CN.cx_zero]
    exact R6.CN.cx_zero_le r.ctl.hc r.ctl.r1 _
  exact r.single (D:=CY.model d J P hor) md inp
    (fun X G h => R6.spn_bal hD b q.ε P hor c.κ 0 X G h) per lk hy
    (by rw [eR]; linarith [Nat.cast_nonneg (α:=ℝ) d,Nat.cast_nonneg (α:=ℝ) J])
    (volume P hor d J)

#print axioms volume
#print axioms Earlier.regular
#print axioms region
end FH.C86P.Physical


/-
The interface for a geometric filling. Produce boundary words, crossings, time windows and the two local types of boxes. The conversion to an integrated lower bound is independent of these choices.
-/
import FH.C8_Passes
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
variable {Pal : Palette} {lam : Record} {f : Face → ℝ} {e : Ext} {S : State}
  {a ω Cm Csep A T R l L : ℝ} {v : V3_D}
  {d : CoreDatum} {ts : Fin d.n → ℝ} {hk : 5 ≤ k}
variable {m : ℝ} {P₀ : Params}

structure Frame (Pal : Palette) (P : Params) (c : DConst) (Q V : Box) (k : ℕ)
    (lam : Record) (f : Face → ℝ) : Prop extends Mesh P c Q V k where
  fit : Pal.Fits P.B
  slots : 2 * (P.B ^ 2 + 16) ≤ Pal.N
  reg : Regular Pal P Q lam f
  smallF : ∀ b, |f b| * (2 * P.B) ^ 2 ≤ 1
  dg : delta Q.s ≤ Pal.gap
  avoid : ∀ b ∈ lam.acts, b.t ∉ Sm3 (grid Q V k)
  plane : ∀ {u : N3}, (∀ i, u i < 2 ^ k) → ∀ {i}, i ≤ 2 ^ dep P V k → ∀ b ∈ lam.acts,
    delta Q.s ≤ |b.t - tplane (cell Q V k u) (dep P V k) i|

structure Plan (Pal : Palette) (P : Params) (c : DConst) (Q V : Box) (k : ℕ) (hk : 5 ≤ k)
    (lam : Record) (d : CoreDatum) (ts : Fin d.n → ℝ) (Cm Csep A T R m : ℝ) where
  W : ℝ → Word
  M : ℕ
  p : Fin M → FreeEvent
  Sl : Set (Fin M → ℝ)
  ne : Sl.Nonempty
  meas : MeasurableSet Sl
  vol : er ((delta V.s)^M) ≤ volume Sl
  nb : (M:ℝ) ≤ m * V.s^2
  w0 : ∀ x ∈ Q.sites, W Q.t0 x = lam.wlo x
  w1 : ∀ x ∈ Q.sites, W Q.t1 x = lam.whi x
  lo : ∀ x ∈ (coreBox V k hk).sites, W (coreBox V k hk).t0 x = d.wlo x
  hi : ∀ x ∈ (coreBox V k hk).sites, W (coreBox V k hk).t1 x = d.whi x
  pass : ∀ t ∈ Sl, StrictMono t ∧ ∀ j, passes univ (boxes Q V k hk) Q (Sm3 (grid Q V k)) (t j) (p j) ∧
    ¬ Kc (coreBox V k hk) (t j) (p j) ∧ ∀ i, t j ≠ ts i
  parts : Parts Pal P Cm Csep V.s A T R (boxes Q V k hk) (shellRc (boxes Q V k hk) lam W d ts p) Sl

def priceCoeff (τ : ℝ) (k : ℕ) (m : ℝ) := max (4 * Real.log 16) (Eg τ (seamCost k) m)
def priceBound (τ : ℝ) (k : ℕ) (m s : ℝ) := priceCoeff τ k m * (s^2 * (1 + Real.log s)^2)

theorem coeff_pos (τ : ℝ) (k : ℕ) (m : ℝ) : 0 ≤ priceCoeff τ k m :=
  le_trans (by positivity) (le_max_left _ _)

theorem Fit.price (h : Fit c Q V k) (τ m : ℝ) :
    wordLoss (coreBox V k h.big) ≤ priceBound τ k m V.s := by
  have a := Real.log_nonneg h.vpos
  have h1 : 1 ≤ (1 + Real.log V.s)^2 := one_le_pow₀ (by linarith)
  exact h.word.trans (mul_le_mul (le_max_left _ _) (le_mul_of_one_le_right (sq_nonneg _) h1)
    (sq_nonneg _) (coeff_pos ..))

theorem plan_one (hS : StateOk P₀ c S) (hM : DR.MeasOk S.Φ) (he : e.ok Q lam)
    (g : Frame Pal S.P c Q V k lam f) (hd : Hops (coreBox V k hk) d)
    (hr : X.CoreRec S.P a ω v V k hk (d.rcd ts))
    (p : Plan Pal S.P c Q V k hk lam d ts Cm Csep A T R m) :
    ∃ (F : Fill) (Y : ℝ≥0∞),
      X.FillOk Pal S.P c Cm Csep S.P.h₀ 1 (12 * 4 ^ k) V.s (size V k) A T
        (Q.vol - (coreBox V k hk).vol) R F ∧
      FillGlue S F (priceBound S.P.τ k m V.s) Y ∧
      (d.Ok (coreBox V k hk) → StrictMono ts →
        extra S e Q (coreBox V k hk) lam d ts Y) := by
  obtain ⟨F,hF,hgl⟩ := assemble (S:=S) (L := priceBound S.P.τ k m V.s)
    p.parts g.toMesh.near_all p.ne g.toFit.count g.toFit.volumes
  refine ⟨F,_,hF,hgl,?_⟩
  intro hD ht
  have hL : Eg S.P.τ (seamCost k) m * (V.s^2 * (1 + Real.log V.s)^2) ≤ priceBound S.P.τ k m V.s :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  have hr' := g.reg
  refine extra_of g.toFit.layout hS.pot hM hS.supp he p.w0 p.w1 ?_ hD hr.2.2.2.wf
    (g.toFit.old_out hr') p.lo p.hi ht (g.toMesh.passes_core hd hr) p.meas p.pass
    g.toFit.vpos g.toFit.seams_bound p.nb hL p.vol
  intro b hb
  obtain ⟨h1,h2,h3,-⟩ := hr'.wf _ hb
  exact ⟨h1,h2,h3,g.avoid _ hb⟩

end FH.C8
#print axioms FH.C8.plan_one

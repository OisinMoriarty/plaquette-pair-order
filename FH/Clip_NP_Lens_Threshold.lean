import FH.Clip_NP_Lens_Frame
open MeasureTheory Filter Topology FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Lens
open FH.RiskH.Lens
open Classical
open FH.R5 (TC TCl)
open FHG (er)

open FH.R6.CN (Data)
open General
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}
theorem thresholds (hv : s.Valid) :
    CN.ThU (CN.thin s.c (s.A+1)) c5 s.q.R₀ ∧ 3000 ≤ s.q.R₀ := by
  have c := hv.hc
  have h := hv.ho
  have huge : 80 * s.c.ϱ ^ 3 ≤ s.q.R₀ := by
    refine le_trans ?_ h
    unfold CN.charge
    have p : (1:ℝ) ≤ s.c.ϱ := by linarith [c.r.1]
    have t : s.c.ϱ ^ 3 ≤ (211*s.c.ϱ)^12 :=
      (pow_le_pow_right₀ p (by norm_num : 3 ≤ 12)).trans
        (pow_le_pow_left₀ (by linarith) (by linarith) _)
    have tt : 1 ≤ (211*s.c.ϱ)^12 := one_le_pow₀ (by linarith)
    nlinarith [mul_nonneg (sub_nonneg.mpr c.pos.2.2.2.2) (show 0 ≤ (211*s.c.ϱ)^12 from by positivity)]
  have lo : (26800:ℝ)^3 ≤ s.c.ϱ^3 := pow_le_pow_left₀ (by norm_num) (by linarith [c.r.1]) _
  have hCv := c.r.2.2.2
  refine ⟨⟨hv.h1,?_,?_,?_⟩,by linarith⟩
  · change 2*s.c.C4 ≤ _
    nlinarith [hv.ht,c.v,c.pos.2.2.2.2]
  · norm_num [c5]
    linarith
  · intro _
    let A := {s.c with Clow := s.A+1}
    have p : 0 < Csh A + 1 := by
      change 0 < s.c.Cn + (s.A+1) + 8*s.c.Cv + 1
      linarith [c.v,c.pos.1,hv.hA]
    change 3 * (8 * |c5| * (Csh A+1) * (s.c.cs/(Csh A+1)) + 16*s.c.Cv) ≤ _
    rw [mul_assoc (8*|c5|),mul_div_cancel₀ _ p.ne']
    norm_num [c5]
    linarith [c.s.2.1,c.s.2.2]
abbrev mdl (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) := model s.g d J s.P hor
abbrev pot0 (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ) :=
  Part.pot (chosen s.g d J) (s.S d J hor k).1
abbrev fam0 (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ) :=
  Part.fam (chosen s.g d J) (s.S d J hor k).2
abbrev basis (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ i ≤ k, General.Good s i) :
    Basis (M:=mdl s d J hor) (Part.agrees (s.M d J hor) (chosen s.g d J) agB) k
      (pot0 s d J hor k) (fam0 s d J hor k) :=
  let ctx := Inset.ctx hv hp hor false (fun i hi => prev i hi.le)
    (Inset.all hv hp hor false (fun i hi => prev i hi.le))
  let fi := (hv.base k d J hor hp).2
  ⟨_,_,_,_,_,_,ctx.kept,ctx.hc,(thresholds hv).1,
    Part.okc _ (spn_ok _ fun i => (fi.ok i).conn.1),⟨ctx.hp,prev _ le_rfl _ _ hor hp,
      ctx.pre.lab,ctx.pre.okm,ctx.pre.pot,ctx.pre.c17,ctx.pre.B⟩,(thresholds hv).2⟩
end FH.RiskH.NP.Lens
#print axioms FH.RiskH.NP.Lens.basis

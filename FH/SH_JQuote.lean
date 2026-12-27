/-
  Divide by the genuine mass lower bound and control all positive-scale rectangular exponential tests simultaneously.
-/
import FH.SH_JWidth
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.Avg
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12
local notation "er" => ENNReal.ofReal
open FH.QG.SH.MF
open FH.QG.SH.MF.Tr hiding Patch
variable {B : Patch} {V Q : Box} {P P₀ : Params} {c : DConst} {S : State} {lam : Record}
variable {d r s a C t D θ ξ Cb Ca Cp : ℝ} {b : V3_D} {x y : Site}
variable {p z : Pos} {n k cp m : ℕ} {fl : FreeList} {H : Observer} {μ : Mean} {o : Fin 3}
variable {Φ : MPot}
variable {α ε A J L : ℝ}

open FH.F8
variable {F : Tilt Graph.empty} {rk : RankRule} {w : ℝ} {ι : Type}

theorem Env.reduce (h : Env P₀ c S Φ D Cp rk) (hs : J14.Sample P₀ c S Q a b lam Ca)
    (t : Boxes ι) (he : t.b = b) (ht : n3 b ≤ Cb*a) (hw : Width w n S.P.σ) :
    t.price S.P (2*Cp) (2 * border P₀ Cp) (interfaces P₀ c Cp) w Q + Cp * a^2 * Q.vol ≤
      Tr.Patch.rate (rateA Cb Ca Cp*a^2*Q.s^3) (rateB P₀ Cp*Q.s^3) S.P.σ n +
      2*Cp*t.bulk + 256*interfaces P₀ c Cp * (n:ℝ)^S.P.σ*t.area w +
      (S.P.p * Q.vol - Ca*(a^2*Q.vol)) := by
  have hi := interfaces_nn P₀ c h.nn (h.ok.same.σ ▸ h.ok.exp.σpos)
  have hj := border_nn P₀ h.nn
  have hn := volume_nn Q
  have hp := h.nn
  have h₁ := mul_le_mul_of_nonneg_left hw.cost (mul_nonneg hj hn)
  have h₂ := mul_le_mul_of_nonneg_left hw.charge (mul_nonneg hi (t.area_nn w))
  have h₃ : n3 b^2 ≤ (Cb*a)^2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht _
  have h₄ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hp hn)
  have h₅ := mul_nonneg (sq_nonneg a) hn
  have h₆ := mul_nonneg hn (Real.rpow_nonneg (Nat.cast_nonneg n) (S.P.σ-1))
  unfold Boxes.price Tr.Patch.rate rateA rateB
  rw [he,← hs.vol]
  linarith only [h₁,h₂,h₄,h₅,h₆]

theorem Env.prices (h : Env P₀ c S Φ D Cp rk) (g : FreeLaw S b Q lam)
    (hs : J14.Sample P₀ c S Q (aR S.P D) b lam Ca) (ht : n3 b ≤ Cb*aR S.P D)
    (hb : n3 b ≤ 1/2) (hd : Q.s ≤ D) (hw : Width w n S.P.σ) (hu : w ≤ Q.s) :
    (watch S.P Q lam).Prices g.mean (2*Cp) (256*interfaces P₀ c Cp * (n:ℝ)^S.P.σ)
      (Tr.Patch.rate (rateA Cb Ca Cp * aR S.P D^2 * Q.s^3) (rateB P₀ Cp*Q.s^3) S.P.σ n) w := by
  have hq : Large Q w := ⟨hu.trans_eq hs.cube.s1.symm,hu.trans_eq hs.cube.s2.symm,
    hu.trans_eq hs.cube.s3.symm⟩
  refine ⟨b,hb,?_⟩
  intro ι t he
  have hw' := h.weigh t hw.min (hu.trans hd) hq hs.wall
  rw [he] at hw'
  apply ENNReal.div_le_of_le_mul
  refine hw'.trans (le_trans ?_ (mul_le_mul_left' hs.mass _))
  rw [er_exp]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (h.reduce hs t he ht hw))

theorem Env.quotes (h : Env P₀ c S Φ D Cp rk) (g : FreeLaw S b Q lam)
    (hs : J14.Sample P₀ c S Q (aR S.P D) b lam Ca) (ht : n3 b ≤ Cb*aR S.P D)
    (hb : n3 b ≤ 1/2) (hd : Q.s ≤ D) (hl : 256 ≤ Q.s) (hr : r ≤ Q.s)
    (hz : Strong (2*Cp) ε) (B : Patch) (ξ : ℝ) :
    Quotes g.mean (watch S.P Q lam) ((B.basis Q ξ).image (rot B.dir)) (2*r) (2*Cp) ε
      (256*interfaces P₀ c Cp) (rateA Cb Ca Cp * aR S.P D^2 * Q.s^3)
      (rateB P₀ Cp*Q.s^3) S.P.σ := by
  have hσ := hs.ok.exp.σpos
  have hσ₁ : S.P.σ ≤ 1 := by linarith [hs.ok.exp.s1,hs.ok.exp.θγ,hs.ok.exp.θpos]
  have hi := interfaces_nn P₀ c h.nn (h.ok.same.σ ▸ hσ)
  have hq := hs.size
  obtain ⟨hA,hB⟩ := rates P₀ hs.price h.nn Cb
  refine ⟨hz,by positivity,hσ,hσ₁,?_,?_,?_⟩
  · rw [mul_assoc,← hs.vol]
    exact one_le_mul_of_one_le_of_one_le hA hs.low
  · exact (Patch.size_basis hs.cube B ξ).trans (le_mul_of_one_le_left (by positivity) hB)
  intro n hn hu
  obtain ⟨w,hw,he⟩ := width hl (s:=n) (by exact_mod_cast hn) (by linarith) hσ hσ₁
  exact ⟨w,he.nn,he.fit,(h.prices g hs ht hb hd he hw).tests⟩

#print axioms Env.quotes
end FH.QG.SH.Avg

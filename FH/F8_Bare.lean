/-
The bare estimate on a rectangular leaf, or the whole box if the mesh
does not fit. Constants multiplying |b|² are chosen before the exponents.
-/
import FH.F8_Pure
import FH.F8_Dyadic
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F8
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR
local notation "er" => ENNReal.ofReal
open FH.HI FH.P
open FHG (prm InI Sub Thr Fix3 Par)
def Bare (P : Params) (Cb C0 : ℝ) := ∀ {g : ℝ} {b : Fin 3 → ℝ} {Φ : FHG.MPot}, Data P g b Φ →
  ∀ {Q : Box}, 1 ≤ Q.len → ∀ {lam : Record}, FHG.Unrestr Q lam → ∀ e,
    FHG.Zo P g b Φ e Q lam ≤ er (Real.exp (FH.F4.bE P Cb C0 g b Q))

theorem bare_model [FHGR.U.Item3] {D : Local} (hD : D.Good) (pref) :
    ∃ Cb > 0, ∃ C0 > 0, ∀ F : Fix3, F.Ok → F.X.P₀.τ = D.τ →
      ∃ t : Thr, ∀ q : Par, q.Ok F t → ∀ R μ m, 1 ≤ R → InI (modelP D pref) F q R μ →
        Sub (modelP D pref) q.ε μ m → Bare (prm (modelP D pref) F q μ m) Cb C0 := by
  obtain ⟨Cs,cp,hs,hp,H⟩ := model_pok hD pref
  obtain ⟨Cb,hb,Hb⟩ := FH.F4.F8 hD.τpos
  obtain ⟨C0,h0,H0⟩ := Hb Cs cp hs hp
  refine ⟨Cb,hb,C0,h0,fun F hF hτ => ?_⟩
  obtain ⟨t,K⟩ := H F hF hτ
  refine ⟨t,fun q hq R μ m hr hu hs g b Φ d Q l lam w e => ?_⟩
  have w' : FH.F4.InBox Q lam := fun a ha => ⟨(w a ha).2.1,(w a ha).2.2.1.le,(w a ha).2.2.2.1.le⟩
  exact (H0 _ (K q hq R μ m hr hu hs) g d.zero b Q d.tilt l Φ d.pot e lam w').1 (fun _ => 1) (fun _ => le_rfl)

theorem lateral {u : ℝ} {Q : Box} (p : 0 < u) (l : Large Q u) :
    ((Q.L1:ℝ)+Q.L2)*Q.len ≤ 2/u*Q.vol := by
  have t := Q.hlen
  rw [div_mul_eq_mul_div,le_div_iff₀ p]
  unfold Box.vol
  linarith only [mul_le_mul_of_nonneg_right l.1 (show 0 ≤ (Q.L2:ℝ)*Q.len by positivity),
    mul_le_mul_of_nonneg_right l.2.1 (show 0 ≤ (Q.L1:ℝ)*Q.len by positivity)]

def main (P : Params) (B : ℝ) (b : Fin 3 → ℝ) := P.p + B * FHG.n3 b ^ 2

theorem Bare.scale {P : Params} {Cb C0 g B T C σ u : ℝ} {b : Fin 3 → ℝ} {Φ : FHG.MPot}
    {Q : Box} {lam : Record} (r : Bare P Cb C0) (d : Data P g b Φ)
    (c0 : 0 ≤ C0) (s : 0 ≤ σ) (c : 0 ≤ C) (t : T + 2*C0 ≤ C)
    (money : C0*(P.ε₀+g) ≤ (B-Cb)*FHG.n3 b^2 + T/u)
    (u1 : 1 ≤ u) (q : Large Q u) (w : FHG.Unrestr Q lam) (e) :
    FHG.Zo P g b Φ e Q lam ≤ er (Real.exp (dens (main P B b) C σ u * Q.vol)) := by
  have p : 0 < u := by linarith
  have v := volume_nn Q
  have f : T/u + C0*(2/u) ≤ C*(u^σ/u) := by
    calc
      _ = (T+2*C0)/u := by ring
      _ ≤ C/u := div_le_div_of_nonneg_right t p.le
      _ ≤ C * (u^σ/u) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (le_mul_of_one_le_right c (Real.one_le_rpow u1 s)) p.le
  refine (r d (u1.trans q.2.2) w e).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
  unfold FH.F4.bE dens main
  rw [show FH.n3 b = FHG.n3 b from rfl]
  linarith only [mul_le_mul_of_nonneg_right money v,mul_le_mul_of_nonneg_left (lateral p q) c0,mul_le_mul_of_nonneg_right f v]

theorem pay {Cb C0 B A u g e : ℝ} {b : Fin 3 → ℝ}
    (p : 0 < u) (c0 : 0 ≤ C0) (h : Cb ≤ B) (a : u*(e+g) ≤ A) :
    C0*(e+g) ≤ (B-Cb)*FHG.n3 b^2 + (C0*A)/u := by
  have q : C0*(e+g) ≤ C0*A/u := by rw [le_div_iff₀ p];linarith only [mul_le_mul_of_nonneg_left a c0]
  exact q.trans (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr h) (sq_nonneg _)))

theorem eps_leaf {q : Par} {F : Fix3} {t : Thr} (h : q.Ok F t)
    {i : ℕ} (a : i = 0 ∨ (mesh i:ℝ) < 3/2*q.Df) : (mesh i:ℝ)*q.ε₀ ≤ 256 := by
  have e := h.e0.1
  have d := h.Df.2
  have c := h.e0.2.2
  rcases a with rfl|a
  · norm_num [mesh,b₀];nlinarith
  · nlinarith

end FH.F8
#print axioms FH.F8.bare_model
#print axioms FH.F8.Bare.scale

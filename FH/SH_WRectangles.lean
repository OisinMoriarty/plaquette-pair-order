/-
  Marked pressure for every tilt fitting a finite family of disjoint rectangular subfields, allowing arbitrary separations.
-/
import FH.SH_WTotal
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF
open FH FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
local notation "er" => ENNReal.ofReal

open FH.F8 FH.BR
variable {Q : Box} {u n : ℕ} {s : ℝ} {G : Graph} {F : Tilt G}
variable {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps w j₀ Cb C₀ K B : ℝ} {b : Fin 3 → ℝ} {j : ℕ}
variable {ι : Type} {P : Params} {σ : ℝ}
variable {V : ℝ}

def Boxes.price (t : Boxes ι) (P : Params) (A B C w : ℝ) (Q : Box) :=
  P.p * Q.vol + A * (n3 t.b ^ 2 * Q.vol + t.bulk) +
    B * (Q.vol * w ^ (-1 + P.σ)) + C * (t.area w * w ^ P.σ)

theorem Setup.rectangles (h : Setup rk X Cs ps c Cb C₀ K w) (hc : 0 ≤ Cs) (hb : 0 < Cb)
    (t : Boxes ι) (hfit : t.Fits c.P F) (hf : AddVert F) (hm : IsMeas F) (v : 0 ≤ V)
    (hv : Ceiling F V) (hw : (mesh 0:ℝ) ≤ w) (hq : Large Q w) (hs : w ≤ s) :
    Bound rk c G F Q s
      (t.price c.P (2*quad X Cb C₀ K) (2 * surfaceC X C₀ K)
        (chargesC X Cs ps C₀ K V * collar X.σ) w Q) := by
  refine (h.profile_est hc hb (t.profile X.σ hfit) hf hm v hv hw hq hs
    (H:=collar X.σ * t.area w) (fun _ => t.total_le hfit h.ok.x.g11.1 Q)).mono ?_
  unfold Boxes.price
  rw [show c.P.σ = X.σ from h.same.2.2.1]
  change c.P.p * Q.vol + quad X Cb C₀ K * t.energy Q + _ + _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (t.energy_le Q) (quad_pos h.ok hb h.c0 h.k1).le]

def RectPressure (rk : RankRule) (X : FHG.Fix3) (Cs ps V : ℝ) :=
  ∃ A > 0, ∃ B > 0, ∃ C > 0, ∀ c, FH.U.SPrior rk (XF X Cs ps) c → 256 ≤ c.Df →
    ∀ w s, (mesh 0:ℝ) ≤ w → w ≤ (1-X.X.cgap)*c.D → w ≤ s → FH.F8.Price X w c.H c.Hact →
    ∀ (Q : Box), Large Q w → ∀ (G : Graph) (F : Tilt G) (ι : Type) (t : Boxes ι),
      t.Fits c.P F → AddVert F → IsMeas F → Ceiling F V →
      Bound rk c G F Q s (t.price c.P A B C w Q)

open FH.T.U in
theorem rect_pressure [FHGR.U.Item3] {D : FH.HI.Local} (hm : FH.U.MeasOk rk)
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X) (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs)
    (st : StdAt (FH.P.modelP D pref) Cs ps) (v : 0 ≤ V) : RectPressure rk X Cs ps V := by
  obtain ⟨Cb,hb,C₀,h0,K,hk,h⟩ := window_model hm hD pref hf ht hc st
  have h₁ := quad_pos hf.ok hb h0 hk
  have h₂ := surfaceC_pos hf.ok h0 hk
  have h₃ := chargesC_pos hf.ok h0 hk hc.le ps v
  have h₄ : 0 < collar X.σ := by
    have := zero_lt_one.trans_le (series_le (show 0 < X.σ from hf.ok.x.g11.1))
    unfold collar
    positivity
  exact ⟨_,mul_pos zero_lt_two h₁,_,mul_pos zero_lt_two h₂,_,mul_pos h₃ h₄,
    fun c hp hd w s hw hu hs hz Q hq G F _ t hfit hF hmF hv =>
      (h c hp hd w ((mesh_one 0).trans hw) hu hz).rectangles hc.le hb t hfit hF hmF v hv hw hq hs⟩

#print axioms rect_pressure
end FH.QG.SH.MF

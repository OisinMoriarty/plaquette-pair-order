/-
  The marked single-field pressure principle for the actual model of F.12, including arbitrary exteriors and flags.
-/
import FH.SH_PUniform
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

def ConstantPressure (rk : RankRule) (X : FHG.Fix3) (Cs ps : ℝ) : Prop :=
  ∃ B > 0, ∃ C > 0, ∀ c, FH.U.SPrior rk (XF X Cs ps) c → 256 ≤ c.Df →
    ∀ w s, (mesh 0:ℝ) ≤ w → w ≤ (1-X.X.cgap)*c.D → w ≤ s → FH.F8.Price X w c.H c.Hact →
    ∀ (Q : Box) (b : Fin 3 → ℝ) (lam : Record) (E : ExtM) (G : Graph) (Fl : List Flag),
    Large Q w → n3 b ≤ 1 → FH.U.GraphOk Q G → (∀ e, c.Λ - s ^ (-c.P.δ) ≤ (G.edge e).charge) →
    FlagsOk c.P c.r₀ s Q Fl → Unrestr Q lam → FH.U.ExtOk E Q lam →
    Zw rk c.P c.g b c.Φ E Q lam G c.H Fl (fun _ => 1) ≤
      er (Real.exp (c.P.p*Q.vol + B * n3 b^2 * Q.vol + C * (Q.vol*w^(-1+X.σ))))

theorem quad_pos (hX : X.Ok) (hb : 0 < Cb) (h0 : 0 < C₀) (hk : 1 ≤ K) :
    0 < quad X Cb C₀ K := by
  have := rateC_nn hX h0 hk
  have := hb.trans_le (le_max_left Cb X.X.C₁)
  unfold quad; positivity

theorem trim_pos (hX : X.Ok) (h0 : 0 < C₀) (hk : 1 ≤ K) :
    0 < trim X C₀ K := by
  have h₁ := FH.F8.budget_pos h0 hk X
  have h₂ := toll_nn X.X.P₀
  have h₃ := remC_nn (show 0 < X.σ from hX.x.g11.1) h₁.le h₂
  unfold trim rateC plainC; positivity

open FH.T.U in
theorem pressure [FHGR.U.Item3] {D : FH.HI.Local} (hm : FH.U.MeasOk rk)
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X) (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs)
    (st : StdAt (FH.P.modelP D pref) Cs ps) : ConstantPressure rk X Cs ps := by
  obtain ⟨Cb,hb,C₀,h0,K,hk,h⟩ := window_model hm hD pref hf ht hc st
  exact ⟨_,quad_pos hf.ok hb h0 hk,_,trim_pos hf.ok h0 hk,
    fun c hp hd w s hw hu hs hz Q b lam E G Fl hQ hb hg hr hF hl he =>
      (h c hp hd w ((mesh_one 0).trans hw) hu hz).zw hw hs hQ hb hg hr hF hl he⟩

#print axioms pressure
#print axioms packed_division
end FH.QG.SH.MF

/- F.17a on the actual lifted rank. All trial laws use the same pressure and short-clock bounds. -/
import FH.I17_Ready
import FH.Ts17_Item
import FH.P12_Final
import FH.Short17_Final
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.I17
open FH FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
open Classical
local notation "er" => ENNReal.ofReal
variable {Q R : Box} {G : Graph} {F : Tilt G}
    {c : Case} {rk : RankRule} {Fl : List Flag} {lam : Record} {E : ExtM}
    {X : FHG.Fix3} {Cs ps w s Cb C₀ : ℝ} {b : Fin 3 → ℝ}
    {ι : Type} {I : Finset ι} {B : ι → Box} {S : Set ℝ} {A : Set V3}
variable {x y z : Site} {i j k : ℤ} {n m a d r : ℕ} {t u : ℝ}
    {l l' : List Timed} {w₀ w₁ w₂ : Word} {e : Timed} {R₀ : Finset Site}
variable {fl : FreeList} {W : Wit} {Y : Fixd} {r' : ℝ}
open FH.QG.SH.MF.Tr
variable {σ C D α L β γ Z κ ξ u₀ : ℝ} {v z₀ : V3}
    {V : Box} {T : Tile} {P : Params}
open FH.T
variable {J κ₀ A M ε : ℝ} {j₀ : ℕ} {ρ : Cnd} {ph : Phase}
    {Df0 CA q θ : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.BP (ratio)

theorem remaining_of (hy : FixOk Y) (f : FundedSeq rk Y) : Ts17.Remaining rk Y := by
  obtain ⟨α,_,L,_,C,_,Z,_,fund⟩ := f
  intro Cb CA ξ κ₀ p k
  refine ⟨Threshold Y,?_⟩
  intro q hq ℓ md cs ws gg h ε e
  filter_upwards [ready hy h p k e (fund le_rfl hq h)] with n d ρ r
  exact (d.1.remnant r).trans (ENNReal.ofReal_le_ofReal d.2)

theorem remaining [FHGR.U.Item3] {D : FH.HI.Local}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) :
    Ts17.Remaining (FH.W.rkF (K.rkK b₀)) (XF X Cs ps) := by
  have y := XF_ok hf.ok hc hp
  have m := K.measOk_of (K.rkK_M b₀)
  have h := Ins.item (K.rkK_loc b₀) m hD pref hf ht hc hp st
  exact remaining_of y (funded_model (K.rkK_loc b₀) m hD pref hf ht hc hp st
    (Short17.tight_of y m h))

theorem item [FHGR.U.Item3] {D : FH.HI.Local}
    (hD : D.Good) (pref) (hf : FHGR.U.Adm3 X)
    (ht : X.X.P₀.τ = D.τ) (hc : 0 < Cs) (hp : 0 < ps)
    (st : FH.T.U.StdAt (FH.P.modelP D pref) Cs ps) :
    FH.U.F_17av (FH.W.rkF (K.rkK b₀)) (XF X Cs ps) :=
  Ts17.item hD pref hf ht hc hp st
    (R12.f12 (K.rkK_ok b₀) (K.measOk_of (K.rkK_M b₀)) hD pref hf ht hc hp st)
    (remaining hD pref hf ht hc hp st)

#print axioms remaining_of
#print axioms remaining
#print axioms item
end FH.I17

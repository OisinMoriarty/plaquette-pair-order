/- A fixed finite alphabet of vector values may be used simultaneously on every fine enough grid. -/
import FH.V22_Strip
import FH.V22_Fraction
import FH.V22_NegPower
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}
open FH.T
variable {X : FHG.Fix3} {Cs ps C₀ B : ℝ} {b z : Fin 3 → ℝ} {β : Subfield}

variable {Z : Finset Vec} {a : Ix → Vec}

def interior_all (rk : RankRule) (Y : Fixd) (c : Case) (q : Vec → ℝ) (Z : Finset Vec)
    (j : ℕ) (ε : ℝ) := ∀ z ∈ Z, Interior rk Y c q j z ε

theorem interior_eventually (t : FH.U.Sq rk Y cs) (h : MarkedAt rk Y cs q)
    (Z : Finset Vec) :
    ∀ᶠ j in atTop, ∀ ε > 0, ∀ᶠ n in atTop, interior_all rk Y (cs n) q Z j ε := by
  have u (z : Vec) : ∀ᶠ j in atTop, ∀ ε > 0, ∀ᶠ n in atTop, Interior rk Y (cs n) q j z ε :=
    eventually_atTop.mpr (inside_bounds h t.top z)
  have v : ∀ᶠ j in atTop, ∀ z ∈ Z, ∀ ε > 0, ∀ᶠ n in atTop, Interior rk Y (cs n) q j z ε :=
    by rw [eventually_all_finset];exact fun z _ => u z
  filter_upwards [v] with j hj ε e
  unfold interior_all;rw [eventually_all_finset];exact fun z hz => hj z hz ε e

def strip_all (rk : RankRule) (Y : Fixd) (c : Case) (q : Vec → ℝ)
    (j : ℕ) (ε : ℝ) := ∀ Q : Box, Large Q (3*dyadic c j/4) →
      Claim rk (raised Y c) Q (dyadic c j) (scale c 0) (localRate c Q 0 q ε)

theorem strip_eventually (hf : X.Ok) (hp : ConstantPressure rk X Cs ps)
    (a : FH.U.Sqv rk (XF X Cs ps) Df0 cs) (hd : 256 ≤ Df0)
    (hq : QOk q cq Cq) (j : ℕ) (e : 0 < ε) :
    ∀ᶠ n in atTop, strip_all rk (XF X Cs ps) (cs n) q j ε := by
  obtain ⟨C,_,hb⟩ := strip_bound hf hp
  have h : -1 + X.σ < -(XF X Cs ps).P₀.γ + -(XF X Cs ps).P₀.γ := by
    change -1 + X.X.P₀.σ < -X.X.P₀.γ + -X.X.P₀.γ
    linarith [hf.x.g11.1,hf.x.g11.2.1]
  filter_upwards [room_eventually a.old j,small_error a.old h e C j,
    a.old.top.eventually_ge_atTop 0] with n b k hD Q hQ
  exact (hb _ (a.old.pri n) (hd.trans (a.pri n).df) _ b.big (fraction_le hD j) Q hQ).strip k hq

#print axioms interior_eventually
#print axioms strip_eventually
end FH.V22

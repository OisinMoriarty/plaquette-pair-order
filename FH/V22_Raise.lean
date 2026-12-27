/- Raised activity for the marked pressure comparison. The prior predicate is unchanged. -/
import FH.V22_Cut
import FH.SH_PPressure
import FH.SH_YLocal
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

def raised (Y : Fixd) (c : Case) : Case :=
  { c with H:=er (lifted Y c), Hact:=er (lifted Y c) }

theorem prior_raised (h : FH.U.SPrior rk Y c) : FH.U.SPrior rk Y (raised Y c) :=
  ⟨h.same,h.std,h.par,h.c11,h.F,h.P,h.L,h.d4⟩

theorem paper (hf : X.Ok) (hm : FH.U.MeasOk rk) (h : FH.U.SPrior rk (XF X Cs ps) c)
    (hd : 256 ≤ c.Df) : Paper rk c := by
  refine ⟨hm,h.c11,?_,by linarith [bare_limit h],?_⟩
  · rw [h.same.2.2.2.2.2.2.2.2.2]
    exact (show 1 ≤ 256 by norm_num).trans hf.x.kk.2.1
  · rw [same_δ h.same]
    exact (del hf).le

theorem price_raised (hf : X.Ok) (hd : 1 ≤ c.D) (hu : 0 < u) (hs : u ≤ c.D) :
    FH.F8.Price X u (raised (XF X Cs ps) c).H (raised (XF X Cs ps) c).Hact := by
  apply FH.F8.Price.down _ hf hu hs
  have xi := (FHGR.exps hf).2.2.1
  have cs : FHG.cstar X.X.P₀ ≤ 1 := by
    unfold FHG.cstar
    exact Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg (X.X.P₀.K:ℝ)]) (neg_nonpos.mpr xi.le)
  have b' : er (1 - c.D^(-X.X.P₀.δ)) ≤ 1 :=
    ENNReal.ofReal_le_one.mpr (sub_le_self _ (by positivity))
  exact ⟨ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left (by positivity : 0 ≤ c.D^X.ξ) cs).trans
    (Real.rpow_le_rpow_of_exponent_le hd hf.x.g5.1.le)),
    (mul_le_mul' b' (le_refl _)).trans_eq (one_mul _),le_rfl⟩

theorem raised_g (Y : Fixd) (hc : 0 < c.D) :
    (raised Y c).g = Real.exp (-(lifted Y c)) := by
  simp only [raised, Case.g,gOf, if_neg ENNReal.ofReal_ne_top]
  exact congrArg (fun t => Real.exp (-t)) (ENNReal.toReal_ofReal (by unfold lifted;positivity :
    0 ≤ lifted Y c))

#print axioms price_raised
#print axioms prior_raised
#print axioms paper
end FH.V22

/- The altered spatial strips carry zero field. Only the single-field pressure estimate is needed there. -/
import FH.V22_Local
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

theorem strip_bound (hf : X.Ok) (hp : ConstantPressure rk X Cs ps) :
    ∃ C > 0, ∀ c : Case, FH.U.SPrior rk (XF X Cs ps) c → 256 ≤ c.Df →
      ∀ d, 1024 ≤ d → d ≤ c.D → ∀ Q, Large Q (3*d/4) →
        Claim rk (raised (XF X Cs ps) c) Q d 0 (c.P.p*Q.vol + C*(Q.vol*(3*d/4)^(-1+X.σ))) := by
  obtain ⟨B,_,C,hC,pc⟩ := hp
  refine ⟨C,hC,?_⟩
  intro c a f d h l Q hQ lam G Fl hl hg he hu
  have g : X.X.cgap ≤ 1/4 := hf.x.gap.2.trans (min_le_right ..)
  have w : (mesh 0:ℝ) ≤ 3*d/4 := by norm_num [mesh,b₀];linarith
  have u : 3*d/4 ≤ (1-X.X.cgap)*c.D := by
    nlinarith [mul_le_mul_of_nonneg_right g (show 0 ≤ c.D by linarith)]
  have z := price_raised (Cs:=Cs) (ps:=ps) hf (show 1 ≤ c.D by linarith)
    (show 0 < 3*d/4 by linarith) (by linarith)
  have x := pc _ (prior_raised a) f _ d w u (by linarith) z Q 0 lam .open_ G Fl hQ
    (by simp [n3]) hg he hu hl trivial
  simpa only [show n3 0 = 0 by simp [n3],zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,
    add_zero] using x

theorem Claim.strip (h : Claim rk (raised Y c) Q d 0 (c.P.p*Q.vol + C*(Q.vol*u)))
    (e : C*u ≤ (primary c)^2 * ε) (hq : QOk q cq Cq) :
    Claim rk (raised Y c) Q d (scale c 0) (localRate c Q 0 q ε) := by
  rw [scale_zero]
  intro lam G Fl hl hg he hu
  refine (h lam G Fl hl hg he hu).trans <| ENNReal.ofReal_le_ofReal <| Real.exp_le_exp.mpr ?_
  have q₀ : 0 ≤ q 0 := (mul_nonneg hq.1.le (sq_nonneg _)).trans (hq.2.2 _).1
  unfold localRate
  linarith only [mul_le_mul_of_nonneg_left e (volume_nn Q),
    mul_nonneg (mul_nonneg (sq_nonneg (primary c)) (volume_nn Q)) q₀]

#print axioms strip_bound
#print axioms Claim.strip
end FH.V22

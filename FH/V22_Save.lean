/- Use the geometric mesh to discard flags and the actual dyadic side to test each child. -/
import FH.V22_Division
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}

variable {s₀ : ℝ} {i : Ix}

theorem Division.store (h : Fits Q d n) (p : Division Q d n) (hp : Paper rk c)
    (hf : FlagsOk c.P c.r₀ s Q Fl) (hs : d ≤ s) :
    Retain (cells n) (cell Q d n) Fl (saved c.P (3*d/4) (cell Q d n) Fl)
      (4 * packC c.P * (Q.vol/(3*d/4))) := by
  let B := fun i => {cell Q d n i with s := 3*d/4}
  have a := p.dv
  have D : Dv (cells n) B Q p.S := ⟨a.sub,a.cov,a.dis,a.vol,a.cnt⟩
  have r := packed_division D hp.hk (show 0 < 3*d/4 by linarith [h.size.pos])
    (fun i _ => h.block i) hf hp.hr (h.size.one.trans hs) hp.hδ
  exact ⟨r.large,r.sub,r.pay⟩

theorem saved_dyadic (B : Ix → Box) (i : Ix) (hf : FlagsOk P s₀ s Q Fl)
    (hs : d ≤ s) (hd : 0 < d) (hδ : 0 ≤ P.δ) :
    FlagsOk P s₀ d (B i) (saved P (3*d/4) B Fl i) := by
  have hd' : 3*d/4 ≤ d := by linarith
  have a := saved_ok hf (hd'.trans hs) (by linarith : 0 < 3*d/4) hδ B i
  refine ⟨fun F h => ⟨(a.scale F h).1,
    (a.scale F h).2.trans (div_le_div_of_nonneg_right hd' (by positivity))⟩,
    a.inside,a.disj,?_,a.law⟩
  intro F hF
  have b := hf.coef F (List.mem_of_mem_filter hF)
  exact ⟨b.1,b.2.trans
    (add_le_add_left (Real.rpow_le_rpow_of_nonpos hd hs (neg_nonpos.mpr hδ)) _)⟩

#print axioms Division.store
#print axioms saved_dyadic
end FH.V22

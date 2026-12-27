/- A conditional parent only needs open bounds on the subboxes. -/
import FH.V22_Save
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

def OpenBound (rk : RankRule) (c : Case) (G : Graph) (F : Tilt G) (Q : Box) (d x : ℝ) : Prop :=
  Safe c G F Q d → ∀ Fl, FlagsOk c.P c.r₀ d Q Fl → ∀ lam, Unrestr Q lam →
    mass Q (cash rk c .open_ Q lam G Fl F) ≤ er (Real.exp x)

theorem Fits.bound (h : Fits Q d n) (hc : Paper rk c) (hF : AddVert F) (hmF : IsMeas F)
    (hs : d ≤ s) {x : Ix → ℝ}
    (hx : ∀ i ∈ cells n, OpenBound rk c G F (cell Q d n i) d (x i)) :
    Bound rk c G F Q s (toll c.P * (Q.vol/(3*d/4)) + ∑ i ∈ cells n, x i) := by
  obtain ⟨p⟩ := h.division
  intro hg Fl hf lam E hw he
  have hr := p.store h hc hf hs
  have hsub : ∀ i ∈ cells n, ∀ r, Unrestr (cell Q d n i) r →
      mass (cell Q d n i) (cash rk c .open_ (cell Q d n i) r G
        (saved c.P (3*d/4) (cell Q d n) Fl i) F) ≤ er (Real.exp (x i)) :=
    fun i hi r hw => hx i hi (hg.child h.size.pos hs hc.hδ (p.dv.sub i hi)) _
      (saved_dyadic _ i hf hs h.size.pos hc.hδ) r hw
  refine (cut hc.hm p.dv hc.pot he hw hF hmF hg.edge hr hg.mv p.crosses
    (U:=fun i => er (Real.exp (x i))) hsub).trans ?_
  rw [← ex_sum,er_exp]
  exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (add_le_add_right (p.fee c hc.pot.small) _))

#print axioms Fits.bound
end FH.V22

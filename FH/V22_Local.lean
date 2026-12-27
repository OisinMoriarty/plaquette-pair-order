/- Pointwise estimates on exact cubes and on zero-field boundary strips. -/
import FH.V22_Raise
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

def primary (c : Case) : ℝ := c.D^(-c.P.γ)
def localRate (c : Case) (Q : Box) (z : Vec) (q : Vec → ℝ) (ε : ℝ) :=
  c.P.p * Q.vol + (primary c)^2 * Q.vol * (q z + ε)

def Claim (rk : RankRule) (c : Case) (Q : Box) (d : ℝ) (b : Vec) (x : ℝ) : Prop :=
  ∀ (lam : Record) (G : Graph) (Fl : List Flag), Unrestr Q lam → FH.U.GraphOk Q G →
    (∀ i, c.Λ - d^(-c.P.δ) ≤ (G.edge i).charge) → FlagsOk c.P c.r₀ d Q Fl →
    Zw rk c.P c.g b c.Φ .open_ Q lam G c.H Fl (fun _ => 1) ≤ er (Real.exp x)

theorem Claim.openBound {x : ℝ} (a : Claim rk c Q d b x)
    (h : EqualOn β Q b) : OpenBound rk c G (currentField c.P G β) Q d x := by
  intro hg Fl hf lam hw
  rw [(h.flat c.P G).eq rk .open_ lam Fl,
    fixed_mass rk c .open_ Q (show plain lam from fun a ha => (hw a ha).1)]
  exact a lam G Fl hw hg.graph hg.price hf

def Interior (rk : RankRule) (Y : Fixd) (c : Case) (q : Vec → ℝ) (j : ℕ) (z : Vec) (ε : ℝ) : Prop :=
  ∀ Q : Box, Q.IsCube → Q.s = dyadic c j →
    Claim rk (raised Y c) Q (dyadic c j) (scale c z) (localRate c Q z q ε)

theorem inside_bounds (h : MarkedAt rk Y cs q) (t : Tendsto (fun n => (cs n).D) atTop atTop)
    (z : Vec) :
    ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ ε > 0, ∀ᶠ n in atTop, Interior rk Y (cs n) q j z ε := by
  obtain ⟨j₀,v⟩ := h z
  refine ⟨j₀,?_⟩
  intro j hj ε hε
  filter_upwards [v j hj ε hε,t.eventually (eventually_gt_atTop 0)] with n a u
  intro Q hQ he lam G Fl hl hg hp hf
  rw [raised_g Y u]
  rw [← he] at hp hf
  exact FH.upper_exp (a Q lam G Fl hQ he hl hg hp hf)

theorem scale_zero (c : Case) : scale c 0 = 0 := by ext; simp [scale]

#print axioms inside_bounds
#print axioms Claim.openBound
end FH.V22

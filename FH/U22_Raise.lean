import FH.U22_Collect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}
variable {s : ℝ}

theorem raise_cost (h : Linear μ S f r δ A B σ)
    (a : A ≤ L) (b : B ≤ N) : Linear μ S f r δ L N σ := by
  intro e he n p q d x y hd hx hy v
  refine (h e he n p q d x y hd hx hy v).cost ?_
  unfold Patch.rate
  gcongr

theorem widen (h : Data μ S F r δ A B σ)
    (a : A ≤ L) (b : B ≤ N) : Data μ S F r δ L N σ :=
  ⟨h.pos,h.nnA.trans a,h.nnB.trans b,h.fine,h.cost,
    raise_cost h.normal a b,raise_cost h.first a b,raise_cost h.second a b⟩

def priceA (α C ε CA : ℝ) :=
  multiplier 0 * (2*(factor (256*C) ε*(fixedA α*CA)))
def priceB (B C M ε : ℝ) :=
  multiplier 0 * (2*(factor (256*C) ε*fixedB B)+16*M)

theorem prepared_data (h : Prepared Y₀ c w β γ α B C M ε)
    (r : R.r ≤ 2*c.D) (s : (S.card:ℝ) ≤ 4096*c.D^3) (o : Fin 3)
    (z : w.A c γ ≤ CA*c.T) :
    Data h.law.sample.mean S (field (watch c w) o) R.r (fraction 0)
      (priceA α C ε CA * c.T) (priceB B C M ε * c.D^3) c.P.σ := by
  have v := h.law.rotated h.strength r s o
  have a := h.law.quad
  have b := h.law.area
  have y := factor_pos (C:=256*C) (by positivity) h.strength.pos
  have x : 0 ≤ multiplier 0 := by norm_num [multiplier,fraction]
  refine widen ((v.inputs h.law.honest.graph h.law.honest.moves h.law.money).data le_rfl) ?_ ?_
  · unfold priceA
    simp only [mul_assoc]
    have i : 0 ≤ fixedA α := by unfold fixedA;positivity
    gcongr
  unfold priceB
  exact le_of_eq (by ring)

#print axioms prepared_data
end FH.U22

import FH.U22_Part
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

def edgeFee (R : Patch) (A B σ M u : ℝ) :=
  (36*R.r*A + 3*R.r^2*u*M)*(2*2^R.m) + 36*R.r*B*(seriesC σ*R.r^σ)

theorem bill (h : Data μ S F R.r δ A B σ) (p : Variation μ f M)
    (a : 0 < u) (b : u ≤ 1) (v : Depth) :
    Bill μ S (dual u) (R.edge F f v) (R.r/4*2^R.m) (edgeFee R A B σ M u) := by
  have r := R.pos
  have x := h.nnA
  have y := h.nnB
  have m := p.price
  refine (Bill.sum R.stages (fun k hk => part h p a b hk v)).bound ?_ ?_
  · rw [←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (geom R) (by positivity : 0 ≤ R.r/8)).trans_eq (by ring)
  unfold levelFee edgeFee
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left (geom R) (by positivity))
    (mul_le_mul_of_nonneg_left (R.series h.pos) (by positivity))

def plainFee (R : Patch) (A B σ M u N : ℝ) :=
  u⁻¹ * edgeFee R A B σ M u + N*(R.r/4*2^R.m*u)

theorem plain (h : Bill μ S (dual u) f (R.r/4*2^R.m) (edgeFee R A B σ M u))
    (hu : 0 < u) (hs : (S.card:ℝ) ≤ N) :
    Paid μ (fun fl => ∑ p ∈ S, |f fl p|) (plainFee R A B σ M u N) := by
  have r := R.pos
  have x := (Nat.cast_nonneg _).trans hs
  refine ((Paid.mul h (inv_pos.mpr hu).le).add
    (Paid.const μ (by positivity : 0 ≤ N*(R.r/4*2^R.m*u)))).shrink ?_
  intro fl _
  simp only [dual,abs_of_pos hu,Finset.sum_sub_distrib,Finset.sum_const,
    nsmul_eq_mul,←Finset.mul_sum]
  have m := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ R.r/4*2^R.m*u)
  field_simp
  linarith only [m]

#print axioms plain
end FH.U22

import FH.T22_Join
import FH.SH_TData
import FH.P12_Variation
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

/- A constant (small) dual weight replaces the scale penalty on the source term.
   The factor 2^k must be retained for summation. -/
def dual (u : ℝ) : Sheet := fun _ _ => u

def costAt (R : Patch) (A B σ : ℝ) (k : ℕ) :=
  R.r*(2^k)^2*Patch.rate (2*A) (2*B) σ (2^k)

theorem scale (h : Data μ S F R.r δ A B σ) (p : Variation μ f M)
    (a : 0 < u) (b : u ≤ 1) (hk : k ∈ R.stages) (t : Test) :
    Scale μ S (mask t (dual u)) F f (2^k) R.r
      (R.r*(2^k)^2/144) (costAt R A B σ k) (u*M) := by
  have hn : 0 < 2^k := Nat.two_pow_pos _
  have hr := R.valid k (R.stage_le hk)
  have he : Tr.Unit (dual u) := fun _ _ => (abs_of_pos a).le.trans b
  have hh := he.masked t
  have hp := R.pos
  have x := h.nnA
  have y := h.nnB
  refine ⟨hn,hr,by positivity,by unfold costAt Patch.rate;positivity,?_,?_,?_,?_⟩
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.normal.rect hh hn hr h.fine.le h.cost x y
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.first.rect hh hn hr h.fine.le h.cost x y
  · simpa only [Nat.cast_pow,Nat.cast_ofNat] using h.second.rect hh hn hr h.fine.le h.cost x y
  apply p.uniform S a.le
  intro fl hl p hp
  unfold mask dual
  split
  · exact (abs_of_pos a).le
  simp [a.le]

#print axioms scale
end FH.U22

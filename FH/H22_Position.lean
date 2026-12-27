import FH.H22_Excess
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def position (Q : Box) (x : Site) (t : ℝ) : Vec :=
  ![((x.1:ℝ)-x0 Q)/Q.L1,((x.2:ℝ)-y0 Q)/Q.L2,(t-Q.t0)/Q.len]

def wallProbe (Q : Box) (f : Vec → ℝ) : Energy :=
  fun x t => Q.s*f (position Q x t)

def wallGrad (Q : Box) (f : Vec → ℝ) : Energy :=
  fun x t => FHE.grad f (position Q x t) 2

theorem half_mem {r : ℕ} {i j : ℤ} (h : i ≤ j) (p : j < i+r) :
    0 ≤ ((j:ℝ)-((i:ℝ)-1/2))/r ∧ ((j:ℝ)-((i:ℝ)-1/2))/r ≤ 1 := by
  have a : (0:ℝ)<r := by exact_mod_cast (show 0 < r by omega)
  have b : (i:ℝ) ≤ j := by exact_mod_cast h
  have u : (j:ℝ) + 1 ≤ i+r := by exact_mod_cast (show j+1 ≤ i+r by omega)
  rw [le_div_iff₀ a,div_le_iff₀ a]
  constructor <;> linarith

theorem position_mem (h : x ∈ Q.sites) (p : t ∈ Set.Icc Q.t0 Q.t1) :
    position Q x t ∈ zone := by
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at h
  have a := half_mem h.1.1 h.1.2
  have b := half_mem h.2.1 h.2.2
  have c : 0 ≤ (t-Q.t0)/Q.len ∧ (t-Q.t0)/Q.len ≤ 1 := by
    rw [le_div_iff₀ Q.hlen,div_le_iff₀ Q.hlen]
    rw [Set.mem_Icc,Box.t1] at p
    constructor <;> linarith
  constructor
  · intro i;fin_cases i <;> [exact a.1;exact b.1;exact c.1]
  · intro i;fin_cases i <;> [exact a.2;exact b.2;exact c.2]

#print axioms position_mem
end FH.H22

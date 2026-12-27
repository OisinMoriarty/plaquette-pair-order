/-
FH.Gc7_Edge. One unit of charge per full edge suffices for the actual small field.
-/
import FH.Gc7_Den
import FH.T_Transl
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Gc7
open FH FH.BP
open Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Q : Box} {w v : Word} {lam : Record} {Ψ : History → ℝ} {pres : List Timed}
  {g a t C D : ℝ} {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {y : FHG.Fld}
  {b : Fin 3 → ℝ} {Φ : FHG.MPot} {G : FHG.Graph} {rk : FHG.RankRule} {H : ℝ≥0∞}
  {Fl : List FHG.Flag} {f : FreeList → ℝ≥0∞}
variable {M : FHG.Model} {F : FHG.Fix3} {q : FHG.Par}
  {μ m s₀ C₁₇ CK Cl Cy u : ℝ} {j d : ℕ} {ext : FHG.ExtM}
variable {Ξ : History → ℝ} {B A S R r l : ℝ} {mk : FHG.Marks}
open FH.Tm7 (boosted)
def price (Q : Box) (G : FHG.Graph) : ℝ :=
  ∑ i, if FHG.Full Q G i then (G.edge i).charge else 0
def reward (Fl : List FHG.Flag) : ℝ := (Fl.map fun F => F.rho*F.r^(3/2:ℝ)).sum
def edge (Q : Box) (G : FHG.Graph) (b : Fin 3 → ℝ) :=
  FHG.edgeX Q 1 G (fun _ => b)

theorem flat (Q : Box) (G : FHG.Graph) : edge Q G 0 = 0 := by simp [edge,FHG.edgeX]

theorem scaled (Q : Box) (G : FHG.Graph) (b : Fin 3 → ℝ) :
    edge Q G (fun i => 24*b i) = 24 * edge Q G b := by
  unfold edge FHG.edgeX
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only
  split <;> ring

theorem tight (h : y.nm ≤ 1/24) : n3 (fun i => 24*y.vec i) ≤ 1 := by
  unfold FHG.Fld.nm at h
  rw [Real.sqrt_le_iff] at h
  rw [n3,Real.sqrt_le_iff]
  refine ⟨zero_le_one,?_⟩
  simp only [Fin.sum_univ_three,FHG.Fld.vec,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  linarith only [h.2,sq_nonneg y.s]

theorem full_price (hg : FHG.GraphOk Q G) (hy : y.nm ≤ 1/24) :
    edge Q G y.vec + price Q (FHGR.lowG G) ≤ price Q G := by
  have t := U.edgeX_leF ((T.graphOk_iff Q G).mp hg) (tight hy)
  rw [T.edgeX_eq] at t
  simp_rw [T.full_eq] at t
  change edge Q G (fun i => 24 * y.vec i) ≤ _ at t
  rw [scaled] at t
  have h : (∑ i, if FHG.Full Q G i then (24:ℝ) else 0) =
      24 * (price Q G - price Q (FHGR.lowG G)) := by
    unfold price FHGR.lowG
    dsimp only
    rw [← Finset.sum_sub_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if FHG.Full Q G i then (24:ℝ) else 0) =
      24 * ((if FHG.Full Q G i then (G.edge i).charge else 0) -
      (if FHG.Full Q G i then (G.edge i).charge-1 else 0))
    split <;> ring
  change 24 * edge Q G y.vec ≤ ∑ i : Fin G.E, if FHG.Full Q G i then (24:ℝ) else 0 at t
  rw [h] at t
  linarith
#print axioms full_price
end FH.Gc7

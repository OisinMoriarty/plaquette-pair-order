/- Summing the physical and reported graph currents, with one explicit translation cost per full edge. -/
import FH.P12_Edge
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.MF.Tr.R12
open FH
local notation "er" => ENNReal.ofReal
variable {μ : Mean} {H : Observer} {o : Fin 3} {Q V : Box} {G : Graph}
variable {A B C D M U t s r α β γ : ℝ}
variable {a b m n L : ℕ} {p q z : Pos} {S : Finset Pos}
variable {u v : Node} {T : Tile} {fl : FreeList} {rk : RankRule}
variable {f : Face} {P : Params}
open FH.HX.Cu
variable {W : FH.QG.SH.Avg.Patch} {x y : Site} {u₁ v₁ : V3}
variable {e : Fin G.E}

def edgeCharge (H : Observer) (o : Fin 3) (L a b : ℕ) : Sheet := fun _ p =>
  ∑ e ∈ active H, if p ∈ bands (base o (tail H.G e)) L a b then (4:ℝ) else 0

theorem edge_nn (H : Observer) (o : Fin 3) (L a b : ℕ) (fl : FreeList) (p : Pos) :
    0 ≤ edgeCharge H o L a b fl p :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem graph_error (hw : Fits W V T) (hg : GraphOk H.Q H.G) (hV : Wide V)
    (hp : Protected H.Q V) (hu : ∀ i, live V (H.G.node i))
    (hd : 4 ≤ D) (hl : D+4 ≤ L) (hc : CapReach rk V H.G D)
    (geo : Bool) (fl : FreeList) :
    |((∑ e, seen geo rk V T H.G e : ℤ):ℝ) -
        sgn T.f * (∑ e ∈ active H, current W V H.G e)| ≤
      edgeCharge H W.dir L W.along W.tall fl (W.index V) := by
  classical
  have hs : ∑ e, seen geo rk V T H.G e = ∑ e ∈ active H, seen geo rk V T H.G e := by
    symm
    exact Finset.sum_subset (Finset.subset_univ _) (fun e _ he =>
      seen_zero hw hg hp (fun hf => he (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)) geo rk)
  rw [hs,Int.cast_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e _ =>
    edge_error hw hg hV (hu _) (hu _) hd hl hc geo)

theorem fee_pos (L : ℕ) : 0 < fee L := by unfold fee;positivity

theorem edge_variation (hm : Paid μ (massBound H) M) (o : Fin 3) (L : ℕ) (R : Patch) :
    Variation μ (edgeCharge H o L R.a R.b) (4*fee L*R.r*M) := by
  have hp := fee_pos L
  have hr := R.pos
  intro S
  refine (hm.mul (by positivity : 0 ≤ 4*fee L*R.r)).shrink ?_
  intro fl _
  have hp₀ (p : Pos) := abs_of_nonneg (edge_nn H o L R.a R.b fl p)
  simp only [hp₀]
  unfold edgeCharge
  rw [Finset.sum_comm]
  have hb (z : Pos) : (∑ p ∈ S, if p ∈ bands z L R.a R.b then (4:ℝ) else 0) ≤ 4*fee L*R.r := by
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    have hc : ((S.filter fun p => p ∈ bands z L R.a R.b).card:ℝ) ≤
        ((bands z L R.a R.b).card:ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card fun _ h => (Finset.mem_filter.mp h).2)
    linarith [bands_card z L R]
  refine (Finset.sum_le_sum fun e _ => hb (base o (tail H.G e))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (show (nFull H.Q H.G:ℝ) ≤ massBound H fl by
    unfold massBound;linarith [Nat.cast_nonneg (α:=ℝ) fl.1,Nat.cast_nonneg (α:=ℝ) (nFull H.Q H.G)])
    (by positivity)

#print axioms edge_variation
#print axioms graph_error
end FH.QG.SH.MF.Tr.R12

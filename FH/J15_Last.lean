/- Each incidence enters at most one terminal tile per virtual cube.
   The number of virtual cubes is fixed before sending the size to infinity. -/
import FH.J15_Lattice
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J15
open FH FH.DR FH.R8.Q FH.HX.Cu FH.J9 FH.J10 FH.J12 Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f)
variable {L : ℕ} {x : ℤ} {e : FreeEvent}


def cubes (V : Box) (k : ℕ) : Finset Box :=
  (Finset.range (2^k) ×ˢ Finset.range (2^k) ×ˢ Finset.range (2^k)).image fun q =>
    subBox V k q.1 q.2.1 q.2.2

def mult (k : ℕ) : ℕ := 2^k*(2^k*2^k)
lemma mult_one (k : ℕ) : 1 ≤ mult k := by change 0 < mult k;unfold mult;positivity

def finalTiles (P : Params) (V : Box) (k : ℕ) :=
  (coreTiles P V k).filter (fun p => p.2.j = lastLevel P.B p.1.s)

lemma member {t : Box × Tile} (ht : t ∈ finalTiles P V k) :
    t.1 ∈ cubes V k ∧ t.2 ∈ allTiles P.B t.1 := by
  obtain ⟨u,-⟩ := Finset.mem_filter.1 ht
  obtain ⟨q,v,w⟩ := Finset.mem_biUnion.1 u
  obtain ⟨T,hT,rfl⟩ := Finset.mem_image.1 w
  simp only [Finset.mem_filter,Finset.mem_product] at v hT
  exact ⟨Finset.mem_image.2 ⟨(q.1,q.2.1,q.2.2.1),by
    simp only [Finset.mem_product];exact ⟨v.1.1,v.1.2.1,v.1.2.2.1⟩,rfl⟩,hT.1⟩

def touches (y : Action) (t : Box × Tile) := y.f = t.2.f ∧ y.foot ∈ t.2.region t.1

lemma count_tiles (h : V.OnLattice) (P : Params) (k : ℕ) (y : Action) :
    ((finalTiles P V k).filter (touches y)).card ≤ mult k := by
  have m : (cubes V k).card ≤ mult k :=
    Finset.card_image_le.trans (by simp [mult])
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst (fun t ht =>
    (member (Finset.mem_filter.1 ht).1).1) ?_) m
  rintro ⟨B,T⟩ ht ⟨D,U⟩ hu he
  dsimp only at he
  subst D
  obtain ⟨ht,x,xt⟩ := Finset.mem_filter.1 ht
  obtain ⟨hu,z,zu⟩ := Finset.mem_filter.1 hu
  obtain ⟨i,a⟩ := member ht
  have v : B.OnLattice := by
    obtain ⟨q,-,e⟩ := Finset.mem_image.1 i
    change _ = B at e
    rw [←e];exact sub_lat h _ _ _ _
  have eq : T = U := uniq v a (x.symm.trans z)
    ((Finset.mem_filter.1 ht).2.trans (Finset.mem_filter.1 hu).2.symm) xt zu
  rw [eq]

lemma kp (h : V.OnLattice) (P : Params) (k : ℕ) (r : Record) :
    (∑ t ∈ finalTiles P V k, KP t.1 r t.2) ≤ mult k * r.acts.length := by
  unfold KP onTile
  induction r.acts with
  | nil => simp
  | cons y l ih =>
    have f (t : Box × Tile) :
        ((y::l).filter fun a => decide (a.f = t.2.f ∧ a.foot ∈ t.2.region t.1)).length =
          (if touches y t then 1 else 0) +
          (l.filter fun a => decide (a.f = t.2.f ∧ a.foot ∈ t.2.region t.1)).length := by
      unfold touches
      rw [List.filter_cons]
      by_cases p : y.f = t.2.f ∧ y.foot ∈ t.2.region t.1
      · rw [if_pos p,if_pos (decide_eq_true p),List.length_cons,add_comm]
      · rw [if_neg p,if_neg (fun e => p (of_decide_eq_true e)),zero_add]
    simp only [f,Finset.sum_add_distrib,List.length_cons,mul_add,mul_one]
    rw [add_comm (mult k * _)]
    refine add_le_add ?_ ih
    simpa [Finset.sum_filter] using count_tiles h P k y

end FH.J15
#print axioms FH.J15.kp

/- Exact registration on a temporal face, including the convention
   for the word at a jump. -/
import FH.J22_Inside
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J22
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}



lemma sites_eq (h : Panel B T) (ht : T.f.temporal = true) :
    T.sites B = Finset.Ico (px B T.j T.k1) (px B T.j (T.k1+1)) ×ˢ
      Finset.Ico (py B T.j T.k2) (py B T.j (T.k2+1)) := by
  obtain ⟨x1,x2,-,-,-⟩ := axis_x h h.h1
  obtain ⟨y1,y2,-,-,-⟩ := axis_y h h.h2
  ext x
  cases p : T.f <;> simp only [p,Face.temporal] at ht <;> try contradiction
  all_goals
    unfold px py at *
    simp [Tile.sites,Box.sites,p,Tile.region,ivl1,ivl2]
    omega

lemma hv_spatial {u : Action} (m : u ∈ hv1 W e) : u.f.temporal = false := by
  cases w : e.2 with
  | pin => simp [hv1,w] at m
  | move x hor a b a' b' =>
    cases hor <;> simp only [hv1,w] at m <;> split_ifs at m <;>
      simp only [List.not_mem_nil,List.mem_singleton] at m <;> try contradiction
    all_goals subst u; rfl

lemma no_temporal (ht : T.f.temporal = true) (B W : Box) (lam : Record) (ℓ : List Ev) :
    onTile B (J10.read W lam ℓ) T = [] := by
  refine List.filter_eq_nil_iff.mpr fun u m => ?_
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp m
  have f : u.f ≠ T.f := fun z => by simp [← z,hv_spatial hy] at ht
  simp [f]

lemma sub_sites (h : Contact W B T) : T.sites B ⊆ W.sites := by
  obtain ⟨x,y,t,X,Y,u⟩ := h.toContains
  intro p hp
  have m := (Finset.mem_filter.mp hp).1
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at m ⊢
  omega

lemma sub_count (h : Contact W B T) (w : Word) :
    count (T.sites B) (rst W.sites w) = count (T.sites B) w := by
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [rst,if_pos (sub_sites h hx)]

lemma patch_sites (h : Contact W B T) (ht : T.f.temporal = true) (V : Box) :
    ((rect B T).rel V).sites V = T.sites B := by
  have ex := (within h).ex
  have ey := (within h).ey
  rw [Patch.sites,rebase_x,rebase_y,rebase_X ex,rebase_Y ey,sites_eq h.panel ht]
  cases p : T.f <;> simp [p,Face.temporal] at ht <;> simp [rect,p]

lemma temporal (h : Contact W B T) (ht : T.f.temporal = true) (V : Box)
    (P : Params) (lam : Record) (ℓ : List Ev) :
    flux P B (J10.read W lam ℓ) T =
      sgn T.f * ((rect B T).rel V).flux P lam V ℓ := by
  have eq : ((rect B T).rel V).dir = 2 := by
    cases p : T.f <;> simp [p,Face.temporal] at ht <;> simp [rect,p,Rect.rel]
  rw [Patch.flux,if_pos eq,patch_sites h ht,rebase_t]
  have e := h.edge
  have t := no_temporal ht B W lam ℓ
  cases p : T.f <;> simp [p,Face.temporal] at ht
  all_goals
    simp only [p,On] at e
    simp only [flux,p,rect,e,sgn,t,sumDn,List.map_nil,List.sum_nil,Int.cast_zero,
      sub_zero]
    simp only [NP,J10.read,HX.Cu.J9.first,J10.Top,sub_count h,J10.parent,one_mul,neg_mul]

end FH.J22
#print axioms FH.J22.temporal

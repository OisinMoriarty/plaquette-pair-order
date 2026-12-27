/-
Interior products and interior occupation of a cube read only the local
relation. This gives both the kernel weight and the complex-field weight.
-/
import FH.CT_Paste
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}
variable {Q Q' : Box} {X : Finset (RC d J)} {ω : Hs d} {ω' : Hs e}
open Classical

def core (J : ℕ) (Q : Box) (ω : Hs d) : List (ℝ × Ac d) := (acs ω).filter fun a => decide (inA Q J a)

lemma mem_core {a} : a ∈ core J Q ω ↔ a ∈ acs ω ∧ inA Q J a := by simp [core]

section
variable (r : A.Rel B X ω ω') (q : A.CR B Q Q') (s : cls' Q ⊆ X) (c : Can J ω) (c' : Can K ω')
include r q s c c'

lemma core_send {a} (m : a ∈ core J Q ω) : A.tick B a ∈ core K Q' ω' := by
  obtain ⟨m,ia⟩ := mem_core.1 m
  have g := good c m
  have t := (q.1.in_time' ⟨g.1,g.2.1⟩).1 ia.1
  obtain ⟨u,hu⟩ := touched g.2.2
  have z := (r.fwd u.1 a.1 g.1 g.2.1 (s (q.1.cell_in (ia.2 u hu) ⟨t.1.le,t.2.le⟩))).2 a.2 ⟨u,hu,rfl⟩ m
  refine mem_core.2 ⟨z.2,?_⟩
  rw [q.2.2]; exact q.1.inner_fwd B ia ⟨g.1,g.2.1⟩

lemma core_perm : (core K Q' ω').Perm ((core J Q ω).map (A.tick B)) := by
  have sf : ∀ {d J : ℕ} [NeZero d] [NeZero J] {A : Tile d J L} {Q : Box} {ω : Hs d}, A.Inner Q →
      ∀ a ∈ core J Q ω, A.Safe a.2 := fun i a m => i.safe (mem_core.1 m).2
  refine (List.perm_ext_iff_of_nodup ((unique c').filter _) (tick_inj (sf q.1) ((unique c).filter _))).2 ?_
  intro a
  constructor
  · intro m
    refine List.mem_map.2 ⟨_,?_,tick_back A (sf q.symm.1 a m)⟩
    exact core_send r.symm q.symm (by rw [q.cell.2]; exact Finset.image_subset_image s) c' c m
  · intro m
    obtain ⟨b,hb,rfl⟩ := List.mem_map.1 m
    exact core_send r q s c c' hb

omit r q s c c' in
lemma prod_core {M : Type} [CommMonoid M] (F : Ac d → M) (Q : Box) (ω : Hs d) :
    (∏ i, if inA Q J (ω.2 i,ω.1.2.2 i) then F (ω.1.2.2 i) else 1) =
      ((core J Q ω).map fun a => F a.2).prod := by
  have k : ∀ l : List (ℝ × Ac d), ((l.filter fun a => decide (inA Q J a)).map fun a => F a.2).prod =
      (l.map fun a => if inA Q J a then F a.2 else 1).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => by_cases m : inA Q J a <;> simp [m,ih]
  rw [core,k,acs,List.map_ofFn,List.prod_ofFn]; rfl

lemma prod_eq {M : Type} [CommMonoid M] {F : Ac d → M} {F' : Ac e → M}
    (hF : ∀ a, F' (A.act B a) = F a) :
    (∏ i, if inA Q J (ω.2 i,ω.1.2.2 i) then F (ω.1.2.2 i) else 1) =
      ∏ i, if inA Q' K (ω'.2 i,ω'.1.2.2 i) then F' (ω'.1.2.2 i) else 1 := by
  rw [prod_core,prod_core,((core_perm r q s c c').map _).prod_eq,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => (hF a.2).symm)

omit r q s c c' in
lemma occ_in (i : A.Inner Q) (ω : Hs d) :
    ocR J ω (fun x t => inS Q x ∧ inT Q J t) =
      ∑ x ∈ Finset.univ.filter fun x => inS Q x, ∫ t in Q.t0..Q.t1, ((vl ω x t).n:ℝ) := by
  unfold ocR
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : inS Q x
  · rw [if_pos hx,intervalIntegral.integral_of_le (Nat.cast_nonneg _),
      intervalIntegral.integral_of_le i.ends.2.1.le,integral_Ioc_eq_integral_Ioo (x:=Q.t0)]
    have sub : Set.Ioo Q.t0 Q.t1 ⊆ Set.Ioc 0 (J:ℝ) := fun t h =>
      ⟨i.ends.1.trans h.1,(h.2.trans i.ends.2.2).le⟩
    rw [← Set.inter_eq_self_of_subset_right sub,← setIntegral_indicator measurableSet_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    simp only [Set.indicator_apply,Set.mem_Ioo,hx,true_and,i.in_time ht.1.le ht.2]
  · simp [hx]

lemma occ_eq : ocR J ω (fun x t => inS Q x ∧ inT Q J t) =
    ocR K ω' (fun x t => inS Q' x ∧ inT Q' K t) := by
  have i := q.1
  have i' := q.symm.1
  rw [occ_in i,occ_in i']
  refine Finset.sum_nbij' (A.s.xy B.s) (B.s.xy A.s) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hx := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
    rw [q.2.2]; exact (i.base_map B (i.base hx)).2 hx
  · intro x hx
    have hx := (Finset.mem_filter.1 hx).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _,?_⟩
    rw [q.symm.2.2]; exact (i'.base_map A (i'.base hx)).2 hx
  · exact fun x hx => xy_back B (i.base (Finset.mem_filter.1 hx).2)
  · exact fun x hx => xy_back A (i'.base (Finset.mem_filter.1 hx).2)
  · intro x hx
    have hx := (Finset.mem_filter.1 hx).2
    have e₀ : Q'.t0 = Q.t0 + A.t.off B.t := by rw [q.2.2]; exact (i.starts B).1
    have e₁ : Q'.t1 = Q.t1 + A.t.off B.t := by rw [q.2.2]; exact (i.starts B).2
    rw [e₀,e₁,← intervalIntegral.integral_comp_add_right (fun t => ((vl ω' (A.s.xy B.s x) t).n:ℝ))]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le i.ends.2.1.le] at ht
    have m := i.time_dom ht
    simp only [r.word m.1 m.2 (s (i.cell_in hx ht))]

theorem weight_eq (P : Params) (g : ℝ) : Din P g Q J ω = Din P g Q' K ω' := by
  unfold Din
  rw [prod_eq r q s c c' (F:=am P g) (F':=am P g) (amp A B P g),occ_eq r q s c c']

theorem field_eq (P : Params) (hor : Bool) (y : C.Fld) :
    wiT Q P hor J y ω = wiT Q' P hor K y ω' := by
  have v : Q'.vol = Q.vol := by rw [q.2.2]; rfl
  unfold wiT
  rw [prod_eq r q s c c' (F:=ta hor y) (F':=ta hor y) (tilt A B hor y),occ_eq r q s c c',v]
end
end Tile
#print axioms Tile.weight_eq
#print axioms Tile.field_eq
end FH.CT

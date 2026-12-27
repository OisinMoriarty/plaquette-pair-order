/-
Determine an observed interior action from the marked physical view.
-/
import FH.CY_Before
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.PA FH.PB FH.R6 FH.C13 FH.HX.Cu
variable {Y : Finset Cell} {H : History} {A : FHG.Marks}
  {a : Timed} {s t : ℝ} {u : Unit1} {w v : Word} {x y : Site}
  {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {pres l : List Timed}

variable {d J : ℕ} [NeZero d] [NeZero J]
  {S : Finset (RC d J)} {h : HB d J} {p : Pl d} {j : ℤ}

def avoids (S : Finset (RC d J)) (Y : Finset Cell) (A : FHG.Marks) :=
  ¬ ∃ z ∈ FH.R6.mrX d J Y A, z.cell ∈ S

theorem mr_off (v : (x,⌊t⌋) ∈ Y) (z : zone S (tp d x) t)
    (off : avoids S Y A) : (x,t) ∉ A := by
  intro m
  apply off
  refine ⟨.ed (cellR (tp d x,t)) (0,tp d x,0) false,?_,zone_self z⟩
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x,t),
    List.mem_filter.mpr ⟨m,decide_eq_true v⟩,rfl⟩)

theorem mr_empty (d J : ℕ) [NeZero d] [NeZero J] (Y : Finset Cell) (A : FHG.Marks) :
    unB (FH.R6.mrX d J Y A) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro a ha
  obtain ⟨m,hm,h⟩ := mem_unB.mp ha
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  contradiction

theorem seen_regular (c : Chart S Y) (sh : Shw Y H h) (r : Clean Y H A) (off : avoids S Y A)
    {v : Pl d × Letter × Letter} (z : zone S v.1 t) (e : seen d Y H t v) :
    vm h.1 v.1 t = v.2.1 ∧ ∃ g : EvT d, isEv Y H t g := by
  obtain ⟨_,pres,n,ts,ev,f,r⟩ := r
  obtain ⟨b,hb,rfl,u,hu,hc,rfl⟩ := e
  rw [f] at hb
  rcases List.mem_append.mp ((FH.R4.chron_perm _).mem_iff.mp hb) with k|k
  · exact (mr_off hc z off (r.visible _ k _ hu hc)).elim
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp k
  exact ⟨before_view c sh r f i hu z hc,free_event r f i c z hu hc⟩

theorem occurrence (c : Chart S Y) (sh : Shw Y H h) {a : Ac d} (ta : (t,a) ∈ acs h.1)
    {v : Pl d × Letter × Letter} (v₀ : v ∈ uo a) (z : zone S v.1 t) :
    Occ Y H t a ∧ seen d Y H t v := by
  obtain ⟨i,e⟩ := mem_acs'.mp ta
  have u : 0 < t ∧ t < J := by
    rw [← show h.1.2 i = t from congrArg Prod.fst e];exact h.2.tm i
  obtain ⟨x,l,b⟩ := c.here z u.1.le u.2
  have k : Occ Y H t a := ((sh _ b t ⟨Int.floor_le _,Int.lt_floor_add_one _⟩).2 a
    ⟨v,v₀,l.symm⟩).mp ta
  refine ⟨k,?_⟩
  cases a with
  | inl g => exact (k.1 _).mp v₀
  | inr p =>
    obtain ⟨_,w,hw,rfl⟩ := k
    exact (List.mem_singleton.mp v₀).symm ▸ hw

#print axioms seen_regular
end FH.CY

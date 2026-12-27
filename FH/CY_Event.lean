/-
All observed units of a free action are precisely that event when it acts in the interior.
-/
import FH.CY_Entry
import FH.CY_Visible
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

theorem no_seenP (np : ¬ pinIn Y H) (t : ℝ) : ¬ seenP Y H t := by
  rintro ⟨a,ha,rfl,pi,u,hu,v⟩
  exact np ⟨a,ha,pi,u,hu,_,v,rfl,Int.floor_le _,Int.lt_floor_add_one _⟩

theorem to_event {e : FreeEvent} {Z : Finset Site} (ok : e.ok Z) (c : Chart S Y)
    (v : ∀ u ∈ e.units, (u.x,⌊t⌋) ∈ Y) : e ∈ evo d := by
  apply evo_mem.mpr
  have k : ∀ u ∈ e.units, u.x ∈ (FHG.tbox d 1).sites := by
    intro u hu
    obtain ⟨l,r,a,b⟩ := c.window (v u hu)
    exact mem_dom.mpr ⟨⟨l,r⟩,a,b⟩
  cases e with
  | pin x l r => exact ⟨k _ List.mem_cons_self,ok.2⟩
  | move x o l r a b => exact ⟨k _ List.mem_cons_self,ok.2.2⟩

theorem free_time (r : Fits Y A w pres ts ev) (i : Fin n)
    (m : a ∈ allActs pres ts ev) (e : a.t = ts i) :
    a = ⟨ts i,(ev i).units,(ev i).isPin⟩ := by
  rcases List.mem_append.mp ((FH.R4.chron_perm _).mem_iff.mp m) with k|k
  · exact (r.fresh i a k e.symm).elim
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp k
  rw [show j = i from r.clock.injective e]

theorem free_event (r : Fits Y A H.w pres ts ev) (f : H.acts = allActs pres ts ev)
    (i : Fin n) (c : Chart S Y) (z : zone S (tp d u.x) (ts i))
    (m : u ∈ (ev i).units) (b : (u.x,⌊ts i⌋) ∈ Y) :
    ∃ e : EvT d, isEv Y H (ts i) e := by
  have k : ∀ v ∈ (ev i).units, (v.x,⌊ts i⌋) ∈ Y :=
    fun _ hv => c.site z b (units_close m hv)
  obtain ⟨B,hB⟩ := r.legal
  let a : Timed := ⟨ts i,(ev i).units,(ev i).isPin⟩
  have ha : a ∈ H.acts := by
    rw [f]
    exact (FH.R4.chron_perm _).mem_iff.mpr (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨i,rfl⟩))
  refine ⟨⟨ev i,to_event (hB i) c k⟩,fun v => ?_,?_⟩
  · constructor
    · intro hv
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
      exact ⟨a,ha,rfl,w,hw,k w hw,rfl⟩
    rintro ⟨a',ha',e,w,hw,_,rfl⟩
    rw [f] at ha'
    rw [free_time r i ha' e] at hw
    exact List.mem_map.mpr ⟨w,hw,rfl⟩
  constructor
  · exact fun q => ⟨a,ha,rfl,q,u,m,b⟩
  rintro ⟨a',ha',e,q,_⟩
  rw [f] at ha'
  rw [free_time r i ha' e] at q
  exact q

#print axioms free_event
end FH.CY

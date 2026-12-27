/-
Split an invisible action into prescribed single-site actions preserving
the two recorded letters at every site it acts on. Retain each visible
action verbatim. No dynamic legality assumption is necessary.
-/
import FH.General_Core
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Inset
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

open FH.RiskH.General Classical
variable {X Y : Finset (RC d J)} {t : ℝ} {x : Pl d} {a b c : Ac d}
variable {ω η : HB d J}

def seen (X : Finset (RC d J)) (t : ℝ) : Ac d → Prop
  | .inl e => Touch X t e
  | .inr _ => True

def sites (a : Ac d) := Finset.univ.filter fun x => (tu a x).isSome

def unit (a : Ac d) (x : Pl d) : Ac d :=
  .inr ([(x,(tu a x).getD (.e,.e))],some 0,false)

def chunk (a : Ac d) (v : Bool) : List (Ac d) :=
  if v then [a] else (sites a).toList.map (unit a)

theorem unit_tu (a : Ac d) (x : Pl d) : tu (unit a x) x = some ((tu a x).getD (.e,.e)) := by
  simp [tu,unit,uo]

theorem sites_mem : x ∈ sites a ↔ (tu a x).isSome = true := by simp [sites]

theorem one_site {u} (h : u ∈ uo (unit a x)) : u.1 = x := by
  simp [unit,uo] at h
  rw [h]

theorem chunk_false : b ∈ chunk a false ↔ ∃ x, (tu a x).isSome = true ∧ unit a x = b := by
  simp [chunk,sites_mem]

theorem distinct (a : Ac d) (v : Bool) : (chunk a v).Nodup := by
  cases v with
  | true => simp [chunk]
  | false =>
    have hi : Function.Injective (unit a) := by
      intro x y h
      simp [unit] at h
      exact h.1
    exact List.Nodup.map hi (sites a).nodup_toList

variable {v : Bool}

theorem good (h : gd a) (hb : b ∈ chunk a v) : gd b := by
  cases v with
  | true => simp [chunk] at hb; exact hb.symm ▸ h
  | false =>
    obtain ⟨x,_,rfl⟩ := chunk_false.mp hb
    exact ⟨x,_,_,0,rfl⟩

theorem nonempty (h : gd a) : ∃ u, u ∈ uo a := by
  cases a with
  | inl e =>
    obtain ⟨e,_⟩ := e
    cases e <;> exact ⟨_,List.mem_map_of_mem List.mem_cons_self⟩
  | inr p =>
    obtain ⟨x,u,v,s,rfl⟩ := h
    exact ⟨_,List.mem_cons_self⟩

theorem original (hb : b ∈ chunk a v) {u} (hu : u ∈ uo b) : ∃ w ∈ uo a, w.1 = u.1 := by
  cases v with
  | true => simp [chunk] at hb; subst b; exact ⟨u,hu,rfl⟩
  | false =>
    obtain ⟨x,hx,rfl⟩ := chunk_false.mp hb
    rw [one_site hu]
    exact tu_uo hx

theorem joint (hb : b ∈ chunk a v) (hc : c ∈ chunk a v) {u w}
    (hu : u ∈ uo b) (hw : w ∈ uo c) (eq : u.1 = w.1) : b = c := by
  cases v with
  | true => simp [chunk] at hb hc; exact hb.trans hc.symm
  | false =>
    obtain ⟨x,_,rfl⟩ := chunk_false.mp hb
    obtain ⟨y,_,rfl⟩ := chunk_false.mp hc
    rw [one_site hu, one_site hw] at eq
    rw [eq]

theorem at_unit (hb : b ∈ chunk a v) (h : (tu b x).isSome = true) : tu b x = tu a x := by
  cases v with
  | true => simp [chunk] at hb; rw [hb]
  | false =>
    obtain ⟨y,hy,rfl⟩ := chunk_false.mp hb
    obtain ⟨u,hu,hx⟩ := tu_uo h
    rw [←hx,one_site hu,unit_tu]
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp hy
    rw [hp]
    rfl

theorem from_unit (v : Bool) (h : (tu a x).isSome = true) :
    ∃ b ∈ chunk a v, tu b x = tu a x := by
  cases v with
  | true => exact ⟨a,List.mem_cons_self,rfl⟩
  | false =>
    refine ⟨unit a x,chunk_false.mpr ⟨x,h,rfl⟩,?_⟩
    obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp h
    rw [unit_tu,hp]
    rfl

end FH.RiskH.Inset
#print axioms FH.RiskH.Inset.joint
#print axioms FH.RiskH.Inset.at_unit

/-
Normalize prescribed inputs against the actual recorded left limit.
The clocks can tie at different sites, so we resort using the real key.
-/
import FH.Weak_Latest
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Weak
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

def trim (ω : Hs d) (t : ℝ) : Ac d → Ac d
  | .inl e => .inl e
  | .inr p => .inr (p.1.map (fun v => (v.1,vm ω v.1 t,v.2.2)),some 0,false)

variable {ω : Hs d} {t : ℝ} {a : Ac d} {x : Pl d}

theorem good (ha : gd a) : gd (trim ω t a) := by
  cases a with
  | inl e => trivial
  | inr p =>
    obtain ⟨x,u,v,s,rfl⟩ := ha
    exact ⟨x,vm ω x t,v,0,rfl⟩

theorem unit (ha : gd a) : ∃ v, v ∈ uo (trim ω t a) := by
  cases a with
  | inl e =>
    obtain ⟨e,he⟩ := e
    cases e <;> exact ⟨_,List.mem_map_of_mem List.mem_cons_self⟩
  | inr p =>
    obtain ⟨x,u,v,s,rfl⟩ := ha
    exact ⟨_,List.mem_cons_self⟩

theorem member {v} (h : v ∈ uo (trim ω t a)) :
    ∃ u ∈ uo a, u.1 = v.1 := by
  cases a with
  | inl e => exact ⟨v,h,rfl⟩
  | inr p =>
    obtain ⟨u,hu,rfl⟩ := List.mem_map.1 h
    exact ⟨u,hu,rfl⟩

theorem reads_at (ha : gd a) :
    (tu (trim ω t a) x).isSome = (tu a x).isSome ∧
    ((tu (trim ω t a) x).getD (.e,.e)).2 = ((tu a x).getD (.e,.e)).2 := by
  cases a with
  | inl e => exact ⟨rfl,rfl⟩
  | inr p =>
    obtain ⟨y,u,v,s,rfl⟩ := ha
    by_cases e : y = x <;> simp [trim,tu,uo,e]

def fixAt (ω : Hs d) (i : Fin ω.1.1) :=
  (ω.2 i,trim ω (ω.2 i) (ω.1.2.2 i))

def fixH (ω : Hs d) := mkH ω.1.2.1 (skt (List.ofFn (fixAt ω)))

variable {ν : HB d J}

omit [NeZero J] in
theorem joint {i j : Fin ν.1.1.1} (h : i ≠ j) (e : (fixAt ν.1 i).1 = (fixAt ν.1 j).1)
    (u) (hu : u ∈ uo (fixAt ν.1 i).2) (v) (hv : v ∈ uo (fixAt ν.1 j).2) :
    u.1 ≠ v.1 := by
  obtain ⟨u',hu',eu⟩ := member hu
  obtain ⟨v',hv',ev⟩ := member hv
  rw [←eu,←ev]
  exact ν.2.dj i j h e u' hu' v' hv'

theorem canonical (ν : HB d J) : Can J (fixH ν.1) := by
  refine can_mk ?_ ?_ ?_ ?_
  · apply List.nodup_ofFn.mpr
    intro i j he
    by_contra ne
    obtain ⟨u,hu⟩ : ∃ u, u ∈ uo (fixAt ν.1 i).2 := unit (ν.2.gd i)
    exact joint ne (congrArg Prod.fst he) u hu u (he ▸ hu) rfl
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ha
    exact ν.2.tm i
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ha
    exact good (ν.2.gd i)
  · intro a ha b hb ne
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.1 hb
    exact joint (fun e => ne (e ▸ rfl))

def fix (ν : HB d J) : HB d J := ⟨fixH ν.1,canonical ν⟩

omit [NeZero J] in
theorem repaired {a : ℝ × Ac d} :
    a ∈ acs (fixH ω) ↔ ∃ i, fixAt ω i = a := by
  rw [fixH,acs_mkH',(skt_pm _).mem_iff,List.mem_ofFn]

end FH.RiskH.Weak
#print axioms FH.RiskH.Weak.canonical

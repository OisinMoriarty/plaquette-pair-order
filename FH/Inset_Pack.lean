/-
Re-sort the split actions using the ordinary torus key. Canonicity covers
simultaneous actions at disjoint sites, with the original time parameter.
-/
import FH.Inset_Chunk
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

def flags (X : Finset (RC d J)) (c : Nm d) (ts : Fin c.1 → ℝ) (i : Fin c.1) :=
  decide (seen X (ts i) (c.2.2 i))

def rows (c : Nm d) (v : Fin c.1 → Bool) (ts : Fin c.1 → ℝ) :=
  (List.finRange c.1).flatMap fun i =>
    (chunk (c.2.2 i) (v i)).map fun b => (ts i,b)

def raw (X : Finset (RC d J)) (w : Hs d) :=
  mkH w.1.2.1 (skt (rows w.1 (flags X w.1 w.2) w.2))

theorem row (z : ℝ × Ac d) (u : Nm d) (v : Fin u.1 → Bool) (ts : Fin u.1 → ℝ) :
    z ∈ rows u v ts ↔ ∃ i, ts i = z.1 ∧ z.2 ∈ chunk (u.2.2 i) (v i) := by
  obtain ⟨t,a⟩ := z
  simp [rows]
  exact exists_congr fun _ => and_comm

theorem raw_mem (X : Finset (RC d J)) (w : Hs d) (z : ℝ × Ac d) :
    z ∈ acs (raw X w) ↔ ∃ i, w.2 i = z.1 ∧ z.2 ∈ chunk (w.1.2.2 i) (flags X w.1 w.2 i) := by
  rw [raw,acs_mkH',(skt_pm _).mem_iff,row]

omit [NeZero J] in
theorem disjoint {i j : Fin ω.1.1.1} (hij : i ≠ j) (ht : ω.1.2 i = ω.1.2 j)
    {v v' : Bool} (h1 : b ∈ chunk (ω.1.1.2.2 i) v) (h2 : c ∈ chunk (ω.1.1.2.2 j) v')
    {u w} (hu : u ∈ uo b) (hw : w ∈ uo c) : u.1 ≠ w.1 := by
  obtain ⟨u',hu',he⟩ := original h1 hu
  obtain ⟨w',hw',hf⟩ := original h2 hw
  rw [←he,←hf]
  exact ω.2.dj i j hij ht _ hu' _ hw'

theorem canon (X : Finset (RC d J)) (ω : HB d J) : Can J (raw X ω.1) := by
  refine can_mk ?_ ?_ ?_ ?_
  · refine List.nodup_flatMap.mpr ⟨fun i _ =>
      List.Nodup.map (fun a b h => congrArg Prod.snd h) (distinct _ _),
      (List.nodup_finRange _).imp fun {i j} hij => ?_⟩
    intro z h1 h2
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h1
    obtain ⟨c,hc,he⟩ := List.mem_map.mp h2
    obtain ⟨ht,rfl⟩ := Prod.mk.inj he
    obtain ⟨u,hu⟩ := nonempty (good (ω.2.gd i) hb)
    exact disjoint (ω:=ω) hij ht.symm hb hc hu hu rfl
  · intro z hz
    obtain ⟨i,hi,_⟩ := (row _ _ _ _).mp hz
    rw [←hi]
    exact ω.2.tm i
  · intro z hz
    obtain ⟨i,_,hi⟩ := (row _ _ _ _).mp hz
    exact good (ω.2.gd i) hi
  · intro z hz z' hz' ne eq u hu w hw e
    obtain ⟨i,hi,h1⟩ := (row _ _ _ _).mp hz
    obtain ⟨j,hj,h2⟩ := (row _ _ _ _).mp hz'
    by_cases h : i = j
    · subst j
      exact ne (Prod.ext eq (joint h1 h2 hu hw e))
    exact disjoint (ω:=ω) h (hi.trans (eq.trans hj.symm)) h1 h2 hu hw e

def rep (X : Finset (RC d J)) (ω : HB d J) : HB d J := ⟨raw X ω.1,canon X ω⟩

end FH.RiskH.Inset
#print axioms FH.RiskH.Inset.canon

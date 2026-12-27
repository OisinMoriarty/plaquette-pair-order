/- Conservation of the net count and parity for the interior run.
   Off-box endpoint letters are fixed to empty by the run itself. -/
import FH.J10_Mark
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J10
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.J9
open Classical
variable {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}


lemma empty_off {l : List Timed} (hr : run l u = some w)
    (hs : ∀ a ∈ l, ∀ x ∈ a.us, x.x ∈ B.sites) (x : Site) (hx : x ∉ B.sites) : u x = w x := by
  have e := (run_ch _ _ _).1 hr x
  have h : alx x l = [] := by
    unfold alx
    rw [List.filter_eq_nil_iff.mpr, List.map_nil]
    intro a ha hh
    obtain ⟨b,hb,rfl⟩ := of_decide_eq_true hh
    exact hx (hs a ha b hb)
  rw [h] at e
  exact Option.some.inj e

def Moves (Q : Box) (ℓ : List Ev) : Prop :=
  ∀ y ∈ ℓ, y.2.ok Q.sites ∧ y.2.isPin = false

lemma zero_sums (h : Moves Q ℓ) (B : Box) :
    FH.Fin.listDn ((inside B ℓ).map FH.HX.Cu.tmE) = 0 ∧
    FH.Fin.listPar ((inside B ℓ).map FH.HX.Cu.tmE) = 0 := by
  have local_ok (y : Ev) (hy : y ∈ inside B ℓ) :
      FH.Fin.unitsDn y.2.units = 0 ∧ FH.Fin.unitsPar y.2.units = 0 := by
    obtain ⟨ok,pin⟩ := h y (List.mem_filter.1 hy).1
    have hu := FH.Fin.free_units _ ok
    refine ⟨hu.1.trans ?_,hu.2.1⟩
    cases y with
    | mk t e =>
      cases e <;> first | rfl | contradiction
  unfold FH.Fin.listDn FH.Fin.listPar
  rw [List.map_map,List.map_map]
  exact ⟨List.sum_eq_zero fun b hb => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hb; exact (local_ok y hy).1,
    List.sum_eq_zero fun b hb => by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 hb; exact (local_ok y hy).2⟩

lemma net (m : Moves Q ℓ) (hu : u = first B lam ℓ) (hw : last B lam ℓ L u = some w)
    (h : ∀ a ∈ (recP B lam L u w).acts, a.u.x ∈ B.sites) :
    (∀ x ∉ B.sites, u x = .e ∧ w x = .e) ∧
    netCount B (recP B lam L u w) = 0 ∧ netParity B (recP B lam L u w) = 0 := by
  let r := recP B lam L u w
  let z := r.timed ++ (inside B ℓ).map FH.HX.Cu.tmE
  have hr : run (chron z) u = some w := hw
  have hs : ∀ a ∈ chron z, ∀ x ∈ a.us, x.x ∈ B.sites := by
    intro a ha x hx
    rcases List.mem_append.1 ((FH.Fin.chron_perm z).mem_iff.1 ha) with ha | ha
    · exact FH.Fin.timed_sites h a ha x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.1 ha
    have hi : inP B y.1 y.2 := of_decide_eq_true (List.mem_filter.1 hy).2
    exact hi.1 x hx
  constructor
  · intro x hx
    rw [← empty_off hr hs x hx,hu]
    simp [first,rst,hx]
  have he := FH.Fin.run_count _ _ _ hr hs
  rw [FH.Fin.listDn_perm (FH.Fin.chron_perm z),FH.Fin.listPar_perm (FH.Fin.chron_perm z)] at he
  unfold z at he
  rw [FH.Fin.listDn_append,FH.Fin.listPar_append,(zero_sums m B).1,(zero_sums m B).2,
    add_zero,add_zero,(FH.Fin.timed_sums r).1,(FH.Fin.timed_sums r).2] at he
  change count B.sites w - count B.sites u - sumDn r.acts = 0 ∧
    parity B.sites w - parity B.sites u - (r.acts.map fun a => a.u.dpar).sum = 0
  rw [he.1,he.2]
  exact ⟨by ring,by ring⟩

end FH.J10
#print axioms FH.J10.net

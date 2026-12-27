/- Restrict the actual ordered parent list to a single box. -/
import FH.J10_Net
import FH.J10_Records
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
variable {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}


open Classical
local notation "tm" => FH.HX.Cu.tmE

def parent (lam : Record) (ℓ : List Ev) := chron (lam.timed ++ ℓ.map tm)

lemma disjoint {y : Ev} (h : Kc B y.1 y.2) : ¬ inP B y.1 y.2 := by
  intro i
  obtain ⟨_,x,o,a,b,a',b',e,n⟩ := h.cross
  have s := i.1
  rw [e] at s
  have s1 := s ⟨x,a,a'⟩ (by simp [FreeEvent.units])
  have s2 := s ⟨nbr x o,b,b'⟩ (by simp [FreeEvent.units])
  exact n ⟨fun _ => s2,fun _ => s1⟩

lemma outside {y : Ev} (h : ¬ Kc B y.1 y.2) :
    inP B y.1 y.2 ∨ (B.t0 < y.1 ∧ y.1 < B.t1 → ∀ i ∈ y.2.units, i.x ∉ B.sites) := by
  by_cases ht : B.t0 < y.1 ∧ y.1 < B.t1
  swap
  · exact Or.inr (fun e => (ht e).elim)
  cases y with
  | mk t e =>
    cases e with
    | pin x a a' =>
      by_cases hx : x ∈ B.sites
      · exact Or.inl ⟨by simpa [FreeEvent.units] using hx,ht⟩
      · exact Or.inr fun _ => by simpa [FreeEvent.units] using hx
    | move x o a b a' b' =>
      have e : x ∈ B.sites ↔ nbr x o ∈ B.sites := by
        by_contra hi
        exact h (Kc.of ht hi)
      by_cases hx : x ∈ B.sites
      · exact Or.inl ⟨by simp [FreeEvent.units,hx,e.mp hx],ht⟩
      · exact Or.inr fun _ => by simp [FreeEvent.units,hx,mt e.mpr hx]

lemma aligned (B : Box) (lam : Record) (u : Word) (hs : Srt ℓ)
    {x : Site} (hx : x ∈ B.sites) :
    alx x (chron ((recP B lam (cross B ℓ) u u).timed ++ (inside B ℓ).map tm)) =
      (alx x (parent lam ℓ)).filter (fun q => decide (B.t0 < q.1 ∧ q.1 < B.t1)) := by
  let Ml := ℓ.filter fun y => ¬ Kc B y.1 y.2
  have pF : (ℓ.map tm).Perm ((cross B ℓ).map tm ++ Ml.map tm) := by
    refine ((List.filter_append_perm (fun y : Ev => decide (Kc B y.1 y.2)) ℓ).symm.map tm).trans ?_
    rw [List.map_append]
    simp only [cross,Ml, decide_not]
    exact List.Perm.refl _
  have pFi : inside B ℓ = (Ml.filter fun y => inP B y.1 y.2) := by
    simp only [inside,Ml]
    rw [List.filter_filter]
    refine List.filter_congr fun y _ => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨fun h => ⟨h,fun hc => disjoint hc h⟩,fun h => h.1⟩
  have pd : ∀ {l : List Ev}, l.Sublist ℓ → (l.map tm).Pairwise fun a b => a.t ≠ b.t :=
    fun h => List.pairwise_map.2 ((hs.sublist h).imp fun x => x.ne)
  exact al_piece (lam := lam) hx
    (fun y hy => disjoint (of_decide_eq_true (List.mem_filter.1 hy).2))
    (fun y hy => outside (of_decide_eq_true (List.mem_filter.1 hy).2))
    u u pF (by rw [pFi]) (pd (List.Sublist.refl _)) (pd List.filter_sublist)

end FH.J10
#print axioms FH.J10.aligned

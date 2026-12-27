/- Per-site action records agree, preserving even multiple wall
   actions tied in time and their original order at that site. -/
import FH.DT_Complement
import FH.J9_Collect
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J17
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

lemma alx_flat (x : Site) (L : List Timed) :
    alx x L = L.flatMap fun a => alx x [a] := by
  induction L with
  | nil => simp [alx]
  | cons a L ih =>
    rw [List.flatMap_cons,← ih,← alx_append]
    rfl

lemma alx_two {t : ℝ} {e : FreeEvent} (h : Interior Q t e) (x : Site) :
    alx x (two t e) = alx x [tmE (t,e)] := by
  have ne := h.ne
  obtain ⟨_,_,u,o,a,b,a',b',rfl,_⟩ := h
  simp [pair] at ne
  by_cases h1 : u = x
  · subst x
    simp [two,tmE,pair,alx,FreeEvent.units,FreeEvent.isPin,Ne.symm ne]
  · by_cases h2 : nbr u o = x <;>
      simp [two,tmE,pair,alx,FreeEvent.units,FreeEvent.isPin,h1,h2]

lemma alx_perm {A B : List Timed} (x : Site) (p : A.Perm B) :
    (alx x A).Perm (alx x B) := by
  unfold alx
  exact (p.filter _).map _

lemma alx_physical (he : ∀ i, Interior Q (ts i) (ev i)) (x : Site) :
    (alx x ((List.finRange (n*2)).map (physical ts ev))).Perm
      (alx x ((lst ts ev).map tmE)) := by
  refine (alx_perm x (phys_perm ts ev)).trans (List.Perm.of_eq ?_)
  unfold lst
  rw [alx_flat,alx_flat x (List.map _ _),List.ofFn_eq_map,List.ofFn_eq_map,← List.flatMap_def,
    List.flatMap_assoc,List.map_map,List.flatMap_map]
  exact List.flatMap_congr fun i _ => (alx_flat _ _).symm.trans (alx_two (he i) x)

lemma fiber_unique {H : List Timed} (p : (alx o H).Perm (alx o (ℓ.map tmE)))
    (s : Srt ℓ) (t : ℝ) :
    alx o (FH.HX.Sh.fib t H) = alx o (FH.HX.Sh.fib t (ℓ.map tmE)) := by
  have h : (alx o (FH.HX.Sh.fib t H)).Perm (alx o (FH.HX.Sh.fib t (ℓ.map tmE))) := by
    unfold FH.HX.Sh.fib
    simp only [alx_filter _ _ (fun u => decide (u=t))]
    exact p.filter _
  let R := alx o (ℓ.map tmE)
  have hd : R.Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_map.mpr ((List.pairwise_map.mpr s : (ℓ.map tmE).Pairwise (fun a b => a.t < b.t)).filter _)
  unfold FH.HX.Sh.fib at h ⊢
  simp only [alx_filter _ _ (fun u => decide (u=t))] at h ⊢
  cases e : R.filter (fun a => decide (a.1 = t)) with
  | nil => rw [e] at h; exact h.eq_nil
  | cons u L =>
    rw [e] at h
    cases L with
    | nil => exact List.perm_singleton.mp h
    | cons v L =>
      have pp := hd.filter (fun a => decide (a.1 = t))
      rw [e] at pp
      have lt := (List.pairwise_cons.mp pp).1 _ (List.mem_cons_self ..)
      have q : ∀ y ∈ u :: v :: L, y.1 = t := by
        rw [← e]
        exact fun _ h => of_decide_eq_true (List.mem_filter.mp h).2
      exact False.elim ((ne_of_lt lt) ((q u (by simp)).trans (q v (by simp)).symm))

end FH.J17

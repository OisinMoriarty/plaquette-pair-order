/-
The physical actions of the inserted graph are exactly the two disjoint site actions of every inserted move, up to a permutation.
-/
import FH.DT_Pair
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

def ix (n : ℕ) (b : Bool) (i : Fin n) := idx n (i,b)
def physical (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (v : Fin (n*2)) : Timed :=
  ⟨ts ((idx n).symm v).1,[pair (ev ((idx n).symm v).1) ((idx n).symm v).2],false⟩

theorem ix_perm (n : ℕ) :
    (List.finRange (n*2)).Perm (List.ofFn fun i => [ix n false i,ix n true i]).flatten := by
  have u (b : Bool) : (List.ofFn (ix n b)).Nodup :=
    List.nodup_ofFn.2 fun _ _ h => (Prod.mk.inj ((idx n).injective h)).1
  have d : (List.ofFn (ix n false) ++ List.ofFn (ix n true)).Nodup := by
    refine List.nodup_append.2 ⟨u _,u _,fun i hi j hj e => ?_⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hi
    obtain ⟨j,rfl⟩ := List.mem_ofFn.1 hj
    exact Bool.false_ne_true (Prod.mk.inj ((idx n).injective e)).2
  refine List.Perm.trans ((List.perm_ext_iff_of_nodup (List.nodup_finRange _) d).2 fun v => ?_)
    (pairs_perm (ix n false) (ix n true)).symm
  obtain ⟨⟨i,b⟩,rfl⟩ := (idx n).surjective v
  simp only [List.mem_finRange,true_iff,List.mem_append,List.mem_ofFn]
  cases b
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨i,rfl⟩

def two (t : ℝ) (e : FreeEvent) : List Timed :=
  [⟨t,[pair e false],false⟩,⟨t,[pair e true],false⟩]

theorem phys_perm (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    ((List.finRange (n*2)).map (physical ts ev)).Perm
      ((List.ofFn fun i => two (ts i) (ev i)).flatten) := by
  have e := (ix_perm n).map (physical ts ev)
  rw [List.map_flatten,List.map_ofFn] at e
  simpa only [Function.comp_def,List.map_cons,List.map_nil,ix,physical,Equiv.symm_apply_apply,two] using e

theorem presG_eq {lam : Record} (h : Unrestr Q lam)
    (he : ∀ i, Interior Q (ts i) (ev i)) :
    presG Q lam (inserted ts ev Λ) = lam.timed ++ (List.finRange (n*2)).map (physical ts ev) := by
  have u : (lam.acts.filter fun a => decide (a.kind ≠ .cap)) = lam.acts :=
    List.filter_eq_self.2 fun a ha => by rw [(h a ha).1]; rfl
  have all (k : ℕ) : List.finRange (k+k) =
      (List.finRange k).map (Fin.castAdd k) ++ (List.finRange k).map (Fin.natAdd k) := by
    rw [← List.ofFn_eq_map,← List.ofFn_eq_map]
    change List.ofFn (fun v : Fin (k+k) => v) = _
    rw [List.ofFn_add]
    rfl
  have f : ((List.finRange (n*2)).filter ((fun v =>
      decide ((node ts ev v).In Q)) ∘ Fin.castAdd (n*2))) = List.finRange (n*2) :=
    List.filter_eq_self.2 fun v _ => decide_eq_true (node_inside (Λ:=Λ) he v)
  unfold presG
  rw [u]
  change lam.timed ++ List.filterMap (fun v => (node ts ev v).timed?)
    (List.filter (fun v => decide ((node ts ev v).In Q)) (List.finRange (n*2+n*2))) = _
  rw [all,List.filter_append,List.filter_map,List.filter_map,f,List.filterMap_append,
    List.filterMap_map,List.filterMap_map]
  have st (l : List (Fin (n*2))) : l.filterMap
      ((fun v => (node ts ev v).timed?) ∘ Fin.natAdd (n*2)) = [] := by
    exact List.filterMap_eq_nil_iff.2 fun _ _ => by
      simp only [Function.comp_apply,node,Fin.append_right,Node.timed?]
  rw [st,List.append_nil]
  have act : ((fun v => (node ts ev v).timed?) ∘ Fin.castAdd (n*2)) = some ∘ physical ts ev := by
    funext v
    simp only [Function.comp_apply,node,Fin.append_left,nd,Node.timed?,unitV,physical]
    rfl
  rw [act,List.filterMap_eq_map]

theorem two_uv {t : ℝ} {e : FreeEvent} (h : Interior Q t e) (x : Site) :
    (two t e).flatMap (UV x) = UV x (FH.HX.Cu.tmE (t,e)) := by
  obtain ⟨_,_,u,o,a,b,a',b',rfl,_⟩ := h
  simp [two,FH.HX.Cu.tmE,pair,UV,FreeEvent.units,FreeEvent.isPin,List.filter_cons]
  split_ifs <;> simp

theorem pres_tv {lam : Record} (h : Unrestr Q lam) (he : ∀ i, Interior Q (ts i) (ev i))
    (L : List Ev) (x : Site) :
    (TV (presG Q lam (inserted ts ev Λ) ++ L.map FH.HX.Cu.tmE) x).Perm
    (TV (lam.timed ++ (lst ts ev ++ L).map FH.HX.Cu.tmE) x) := by
  rw [presG_eq h he,List.map_append,List.append_assoc,TV,TV,List.flatMap_append,
    List.flatMap_append,List.flatMap_append,List.flatMap_append]
  refine List.Perm.append_left _ (List.Perm.append_right _ ?_)
  refine ((phys_perm ts ev).flatMap_right (UV x)).trans (List.Perm.of_eq ?_)
  unfold lst
  rw [List.ofFn_eq_map,List.ofFn_eq_map,← List.flatMap_def,List.flatMap_assoc,
    List.map_map,List.flatMap_map]
  exact List.flatMap_congr fun i _ => two_uv (he i) x

end Charge
end FH.DT
#print axioms FH.DT.Charge.pres_tv


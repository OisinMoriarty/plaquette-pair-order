/-
Decomposition of rcB into contributions of single exterior actions.
Only clocks in the open interval with a unit in the base can contribute.
-/
import FH.P84S_Contacts
open FH.PA FH.PB FH.R6 Classical
noncomputable section
namespace FH.P84S

variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}
    {a : Ac n} {z : Site} {r : ℝ × Ac n}

def cutHalf (t : ℝ) (u : Pl n × Letter × Letter) (z : Site) (f : Face) : Action :=
  ⟨t,⟨z,u.2.1,u.2.2⟩,f,faceFoot f z t,.half⟩

def oneSite (Q : Box) (a : Ac n) (t : ℝ) (u : Pl n × Letter × Letter) (z : Site) :
    List Action := (sideOf Q a z).toList.map (cutHalf t u z)

def oneUnit (Q : Box) (a : Ac n) (t : ℝ) (u : Pl n × Letter × Letter) :
    List Action := (Q.sites.toList.filter fun z => decide (tp n z = u.1)).flatMap
      (oneSite Q a t u)

def portion (Q : Box) (r : ℝ × Ac n) : List Action :=
  if inT Q n r.1 ∧ isMk r.2 = false then
    (uo r.2).flatMap (oneUnit Q r.2 (Q.t0+Q.len/2 + cdf n (r.1 - (Q.t0+Q.len/2))))
  else []

def relevant (Q : Box) (r : ℝ × Ac n) : Prop :=
  r.1 ∈ Set.Ioo Q.t0 Q.t1 ∧ ∃ u ∈ uo r.2, inS Q u.1

theorem wall_acts (Q : Box) (e : ExB n n) :
    (rcB Q e).acts = (acs e.2.2.1).flatMap (portion Q) := by
  unfold rcB recT portion
  dsimp only
  refine List.flatMap_congr fun r _ => ?_
  split
  · refine List.flatMap_congr fun u _ => List.flatMap_congr fun z _ => ?_
    unfold oneSite sideOf gate outsideAt
    dsimp only [step]
    split_ifs <;> rfl
  · rfl

theorem wall_halves (Q : Box) (e : ExB n n) (a : Action)
    (ha : a ∈ (rcB Q e).acts) : a.kind = .half := by
  rw [wall_acts] at ha
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp ha
  unfold portion at hr
  split at hr
  · obtain ⟨u,_,hu⟩ := List.mem_flatMap.mp hr
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.mp hu
    obtain ⟨f,_,rfl⟩ := List.mem_map.mp hz
    rfl
  · contradiction

theorem unit_empty (Q : Box) (a : Ac n) (t : ℝ) {u : Pl n × Letter × Letter}
    (hu : ¬inS Q u.1) : oneUnit Q a t u = [] := by
  have he : (Q.sites.toList.filter fun z => decide (tp n z = u.1)) = [] :=
    List.filter_eq_nil_iff.mpr fun z hz k => hu ((inS_iff Q _).mpr
      ⟨z,Finset.mem_toList.mp hz,of_decide_eq_true k⟩)
  unfold oneUnit
  rw [he,List.flatMap_nil]

theorem portion_relevant (h : Interior n Q) {ω : HB n n} (hr : r ∈ acs ω.1)
    (he : ¬relevant Q r) : portion Q r = [] := by
  unfold portion
  split
  · rename_i hv
    obtain ⟨h₁,h₂⟩ := act_time (ω:=ω) (t:=r.1) (a:=r.2) hr
    have ht := (h.clock h₁.le h₂.le).mp hv.1
    exact List.flatMap_eq_nil_iff.mpr fun u hu => unit_empty _ _ _ (fun hs => he ⟨ht,u,hu,hs⟩)
  · rfl

namespace Motion

theorem cut_half (m : Motion) (t : ℝ) (u : Pl n × Letter × Letter) (z : Site) (f : Face) :
    cutHalf (m.t.real t) (m.unit u) (m.site z) (m.face f) =
      m.action (cutHalf t u z f) := by
  have h := m.action_foot (a:=cutHalf t u z f) rfl
  unfold action at h ⊢
  simp only [cutHalf,unit,u1] at h ⊢
  rw [h]

namespace CR
variable (c : m.CR n Q Q')
include c

theorem one_site (a : Ac n) (t : ℝ) (u : Pl n × Letter × Letter) (hz : z ∈ Q.sites) :
    oneSite Q' (m.ac a) (m.t.real t) (m.unit u) (m.site z) =
    (oneSite Q a t u z).map m.action := by
  unfold oneSite
  rw [c.side_of a hz]
  cases sideOf Q a z <;> simp [cut_half]

theorem one_unit (a : Ac n) (t : ℝ) (u : Pl n × Letter × Letter) :
    oneUnit Q' (m.ac a) (m.t.real t) (m.unit u) =
    (oneUnit Q a t u).map m.action := by
  by_cases hu : inS Q u.1
  · obtain ⟨z,hz,he⟩ := (inS_iff Q _).mp hu
    have he' : tp n (m.site z) = (m.unit u).1 := by rw [← m.pl_tp,he]; rfl
    have hx := (c.site_mem _).mpr hz
    unfold oneUnit
    rw [←he',←he, filt_one Q c.sizes.1 c.sizes.2 hz,
      filt_one Q' c.symm.sizes.1 c.symm.sizes.2 hx]
    simpa only [List.flatMap_cons,List.flatMap_nil,List.append_nil] using c.one_site a t u hz
  · have h' : ¬inS Q' (m.unit u).1 := fun h => hu ((c.base _).mp h)
    rw [unit_empty _ _ _ (u:=u) hu,unit_empty _ _ _ (u:=m.unit u) h',List.map_nil]

theorem portion_perm (hr : relevant Q r) :
    (portion Q' (m.actP r)).Perm ((portion Q r).map m.action) := by
  have ht := Set.Ioo_subset_Icc_self hr.1
  have hs := (c.slots _).mpr hr.1
  have ht' := Set.Ioo_subset_Icc_self hs
  have t := c.interior.local_time ht
  have t' := c.interior'.local_time ht'
  have e := (c.interior.clock t.1.le t.2.le).mpr hr.1
  have e' := (c.interior'.clock t'.1.le t'.2.le).mpr hs
  simp only [portion,actP,ac_isMk,e,e',true_and,c.interior.raw_time ht,c.interior'.raw_time ht']
  split
  · refine (List.Perm.flatMap_right _ (m.uo_perm r.2)).trans ?_
    rw [List.flatMap_map,List.map_flatMap]
    exact List.Perm.of_eq (List.flatMap_congr fun u _ => c.one_unit _ _ u)
  · simp
end CR
end Motion
end FH.P84S
#print axioms FH.P84S.wall_acts
#print axioms FH.P84S.wall_halves
#print axioms FH.P84S.portion_relevant
#print axioms FH.P84S.Motion.CR.one_unit
#print axioms FH.P84S.Motion.CR.portion_perm

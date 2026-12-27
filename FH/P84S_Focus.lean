/-
Exterior actions that can contribute to rcB, matched locally at the
actual clock of one of their interior units. The action lists are
canonically sorted in separately chosen orders.
-/
import FH.P84S_Portions
open FH.PA FH.PB FH.R6 Classical
noncomputable section
namespace FH.P84S

variable {n : ℕ} [NeZero n] {Q Q' : Box} {m : Motion}
    {p p' : Input n} {r : ℝ × Ac n} {S : Finset (RC n n)}

theorem ext_membership :
    r ∈ acs (ext Q p).2.2.1 ↔ r ∈ acs p.1.1 ∧ ¬inA Q n r := by
  simp only [ext,extC,acs_mkH',List.mem_filter,decide_eq_true_eq]

def focus (Q : Box) (p : Input n) :=
  (acs (ext Q p).2.2.1).filter fun a => decide (relevant Q a)

theorem focus_mem :
    r ∈ focus Q p ↔ (r ∈ acs p.1.1 ∧ ¬inA Q n r) ∧ relevant Q r := by
  simp only [focus,List.mem_filter,decide_eq_true_eq,ext_membership]

theorem acs_nodup {ω : Hs n} (h : Can n ω) : (acs ω).Nodup :=
  (srt_pw h).imp fun q r => (ne_of_lt q) (congrArg key r)

lemma focus_nodup (Q : Box) (p : Input n) : (focus Q p).Nodup :=
  (acs_nodup (Rok_ext Q p.1 p.2).can).filter _

theorem focus_acts (h : Interior n Q) (p : Input n) :
    (rcB Q (ext Q p)).acts = (focus Q p).flatMap (portion Q) := by
  rw [wall_acts]
  unfold focus
  suffices ∀ l : List (ℝ × Ac n), (∀ a ∈ l, a ∈ acs p.1.1) →
      l.flatMap (portion Q) = (l.filter fun a => decide (relevant Q a)).flatMap (portion Q) from
    this _ (fun _ ha => (ext_membership.mp ha).1)
  intro l
  induction l with
  | nil => intro; rfl
  | cons a l ih =>
    intro hq
    have hl := ih fun b hb => hq b (List.mem_cons_of_mem _ hb)
    by_cases e : relevant Q a
    · rw [List.filter_cons_of_pos (by simpa using e),List.flatMap_cons,List.flatMap_cons,hl]
    · rw [List.filter_cons_of_neg (by simpa using e),List.flatMap_cons,
        portion_relevant h (ω:=p.1) (hq a List.mem_cons_self) e,hl,List.nil_append]

lemma flat_perm {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ a ∈ l, (f a).Perm (g a)) : (l.flatMap f).Perm (l.flatMap g) := by
  induction l with
  | nil => exact List.Perm.nil
  | cons a l ih =>
    rw [List.flatMap_cons,List.flatMap_cons]
    exact (h a List.mem_cons_self).append (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

namespace Motion.CR
variable (c : m.CR n Q Q') (k : m.Match S p.1.1 p'.1.1) (hs : cls' Q ⊆ S)
include c

theorem relevant_map (h : relevant Q r) : relevant Q' (m.actP r) := by
  obtain ⟨ht,u,hu,he⟩ := h
  exact ⟨(c.slots _).mpr ht,m.unit u,m.mem_uo.mpr hu,(c.base _).mpr he⟩

include k hs

theorem focus_map (h : r ∈ focus Q p) : m.actP r ∈ focus Q' p' := by
  obtain ⟨⟨hr,ha⟩,hv⟩ := focus_mem.mp h
  refine focus_mem.mpr ⟨⟨?_,fun e => ha ((c.act _).mp e)⟩,c.relevant_map hv⟩
  obtain ⟨ht,u,hu,he⟩ := hv
  exact ((c.patch hs k he (Set.Ioo_subset_Icc_self ht)).events r.2
    (at_iff.mpr ⟨u,hu,rfl⟩)).mp hr

theorem focus_perm : (focus Q' p').Perm ((focus Q p).map m.actP) := by
  refine (List.perm_ext_iff_of_nodup (focus_nodup _ _)
    ((focus_nodup _ _).map m.actP_inj)).mpr ?_
  intro a
  constructor
  · intro ha
    have hs' : cls' Q' ⊆ S.image m.rc := by rw [c.cc]; exact Finset.image_subset_image hs
    exact List.mem_map.mpr ⟨_,c.symm.focus_map k.symm hs' ha,m.actP_actP a⟩
  · intro ha
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
    exact c.focus_map k hs hr

theorem acts_perm :
    (rcB Q' (ext Q' p')).acts.Perm ((rcB Q (ext Q p)).acts.map m.action) := by
  rw [focus_acts c.interior,focus_acts c.interior']
  refine (List.Perm.flatMap_right _ (c.focus_perm k hs)).trans ?_
  rw [List.flatMap_map,List.map_flatMap]
  exact flat_perm fun u hu => c.portion_perm (focus_mem.mp hu).2

end Motion.CR
end FH.P84S
#print axioms FH.P84S.ext_membership
#print axioms FH.P84S.focus_acts
#print axioms FH.P84S.Motion.CR.focus_perm
#print axioms FH.P84S.Motion.CR.acts_perm

/-
FH.R6_Out: **the exterior path is determined by the record**: two canonical histories with the same exterior actions, the same word at time 0 off the seam and the same word at `t_+` on the base have the same letters at every exterior point (`ext_vl`), so the same exterior consistency (`Bou_congr`), exterior weight (`Dou_congr`) and word at `t_-`.
For every position of the cube on the time circle. Used for (C1) and for the locality of the kernel. No axioms, no `sorry`.
-/
import FH.R6_Msr
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
section seg
variable {ω ω' : Hs d} {x : Pl d}
lemma mem_acs' {ω : Hs d} {a : ℝ × Ac d} : a ∈ acs ω ↔ ∃ i, (ω.2 i, ω.1.2.2 i) = a := by unfold acs; rw [List.mem_ofFn]
/-- same actions at `x` from `b` on (as far as `p`), same letter just before `b` -/
lemma seg_aux (hc : Can J ω) (hc' : Can J ω') {b : ℝ} (p : ℝ → Prop) (hp : ∀ s s', s ≤ s' → p s' → p s)
    (h : ∀ s, b ≤ s → p s → ∀ a : Ac d, (tu a x).isSome = true → ((s, a) ∈ acs ω ↔ (s, a) ∈ acs ω')) {i : Fin ω.1.1} (hb : b ≤ ω.2 i) (hi : p (ω.2 i)) (hA : At ω x i) (hm : ∀ j, p (ω.2 j) → At ω x j → j ≤ i) :
    ∃ i' : Fin ω'.1.1, ω'.2 i' = ω.2 i ∧ At ω' x i' ∧ outL ω' x i' = outL ω x i ∧ ∀ j, p (ω'.2 j) → At ω' x j → j ≤ i' := by
  obtain ⟨i', e⟩ := mem_acs'.1 ((h _ hb hi _ hA).1 (mem_acs'.2 ⟨i, rfl⟩))
  have e1 : ω'.2 i' = ω.2 i := congrArg Prod.fst e
  have e2 : ω'.1.2.2 i' = ω.1.2.2 i := congrArg Prod.snd e
  have hA' : At ω' x i' := by unfold At; rw [e2]; exact hA
  refine ⟨i', e1, hA', by unfold outL; rw [e2], fun j hj ha => ?_⟩
  by_cases q : b ≤ ω'.2 j
  · obtain ⟨j', f⟩ := mem_acs'.1 ((h _ q hj _ ha).2 (mem_acs'.2 ⟨j, rfl⟩))
    have f1 : ω.2 j' = ω'.2 j := congrArg Prod.fst f
    have f2 : ω.1.2.2 j' = ω'.1.2.2 j := congrArg Prod.snd f
    have le := can_le hc (hm j' (by rw [f1]; exact hj) (by unfold At; rw [f2]; exact ha))
    rw [f1, ← e1] at le
    rcases le.eq_or_lt with r | r
    · exact (at_uniq hc' r ha hA').le
    · exact (can_mono hc' r).le
  · exact (can_mono hc' (by rw [e1]; linarith [not_le.1 q])).le
lemma vl_pre {b t : ℝ} (hbt : b ≤ t) (h : ∀ i, b ≤ ω.2 i → ω.2 i ≤ t → ¬ At ω x i) : vl ω x t = vm ω x b := by
  by_cases hs : ∃ i, ω.2 i < b ∧ At ω x i
  · obtain ⟨i, h1, h2, h3⟩ := last_ex (· < b) hs
    rw [vm_last h1 h2 h3]
    exact vl_last (h1.le.trans hbt) h2 fun j hj ha => h3 j (by by_contra q; exact h j (not_lt.1 q) hj ha) ha
  · push_neg at hs
    rw [vm_none hs]
    exact vl_none fun j hj ha => by
      rcases lt_or_ge (ω.2 j) b with q | q
      · exact hs j q ha
      · exact h j q hj ha
lemma vm_pre {b t : ℝ} (hbt : b ≤ t) (h : ∀ i, b ≤ ω.2 i → ω.2 i < t → ¬ At ω x i) : vm ω x t = vm ω x b := by
  by_cases hs : ∃ i, ω.2 i < b ∧ At ω x i
  · obtain ⟨i, h1, h2, h3⟩ := last_ex (· < b) hs
    rw [vm_last h1 h2 h3]
    exact vm_last (h1.trans_le hbt) h2 fun j hj ha => h3 j (by by_contra q; exact h j (not_lt.1 q) hj ha) ha
  · push_neg at hs
    rw [vm_none hs]
    exact vm_none fun j hj ha => by
      rcases lt_or_ge (ω.2 j) b with q | q
      · exact hs j q ha
      · exact h j q hj ha
theorem seg_vl (hc : Can J ω) (hc' : Can J ω') {b t : ℝ} (hbt : b ≤ t) (h : ∀ s, b ≤ s → s ≤ t → ∀ a : Ac d, (tu a x).isSome = true → ((s, a) ∈ acs ω ↔ (s, a) ∈ acs ω')) (hb : vm ω x b = vm ω' x b) :
    vl ω x t = vl ω' x t := by
  by_cases hs : ∃ i, (b ≤ ω.2 i ∧ ω.2 i ≤ t) ∧ At ω x i
  · obtain ⟨i, h1, h2, h3⟩ := last_ex (fun s => b ≤ s ∧ s ≤ t) hs
    have hm : ∀ j, ω.2 j ≤ t → At ω x j → j ≤ i := fun j hj ha => by
      by_cases q : b ≤ ω.2 j
      · exact h3 j ⟨q, hj⟩ ha
      · exact (can_mono hc ((not_le.1 q).trans_le h1.1)).le
    obtain ⟨i', e1, e2, e3, e4⟩ := seg_aux hc hc' (· ≤ t) (fun s s' h1 h2 => h1.trans h2) h h1.1 h1.2 h2 hm
    rw [vl_last h1.2 h2 hm, vl_last (e1 ▸ h1.2) e2 e4, e3]
  · push_neg at hs
    rw [vl_pre hbt fun i p q => hs i ⟨p, q⟩, vl_pre hbt fun i p q ha => ?_, hb]
    obtain ⟨j, f⟩ := mem_acs'.1 ((h _ p q _ ha).2 (mem_acs'.2 ⟨i, rfl⟩))
    have f1 : ω.2 j = ω'.2 i := congrArg Prod.fst f
    exact hs j ⟨f1 ▸ p, f1 ▸ q⟩ (by unfold At; rw [show ω.1.2.2 j = ω'.1.2.2 i from congrArg Prod.snd f]; exact ha)
theorem seg_vm (hc : Can J ω) (hc' : Can J ω') {b t : ℝ} (hbt : b ≤ t) (h : ∀ s, b ≤ s → s < t → ∀ a : Ac d, (tu a x).isSome = true → ((s, a) ∈ acs ω ↔ (s, a) ∈ acs ω')) (hb : vm ω x b = vm ω' x b) :
    vm ω x t = vm ω' x t := by
  by_cases hs : ∃ i, (b ≤ ω.2 i ∧ ω.2 i < t) ∧ At ω x i
  · obtain ⟨i, h1, h2, h3⟩ := last_ex (fun s => b ≤ s ∧ s < t) hs
    have hm : ∀ j, ω.2 j < t → At ω x j → j ≤ i := fun j hj ha => by
      by_cases q : b ≤ ω.2 j
      · exact h3 j ⟨q, hj⟩ ha
      · exact (can_mono hc ((not_le.1 q).trans_le h1.1)).le
    obtain ⟨i', e1, e2, e3, e4⟩ := seg_aux hc hc' (· < t) (fun s s' h1 h2 => h1.trans_lt h2) h h1.1 h1.2 h2 hm
    rw [vm_last h1.2 h2 hm, vm_last (e1 ▸ h1.2) e2 e4, e3]
  · push_neg at hs
    rw [vm_pre hbt fun i p q => hs i ⟨p, q⟩, vm_pre hbt fun i p q ha => ?_, hb]
    obtain ⟨j, f⟩ := mem_acs'.1 ((h _ p q _ ha).2 (mem_acs'.2 ⟨i, rfl⟩))
    have f1 : ω.2 j = ω'.2 i := congrArg Prod.fst f
    exact hs j ⟨f1 ▸ p, f1 ▸ q⟩ (by unfold At; rw [show ω.1.2.2 j = ω'.1.2.2 i from congrArg Prod.snd f]; exact ha)
end seg
/-! ## the exterior of a cube -/
open Classical in
/-- exterior points of `[0,J]`, with the ends of the interval -/
def Exp (Q : Box) (J : ℕ) (x : Pl d) (t : ℝ) : Prop := ¬ inS Q x ∨ if inT Q J 0 then mdR J Q.t1 ≤ t ∧ t ≤ md J Q.t0 else t ≤ md J Q.t0 ∨ mdR J Q.t1 ≤ t
lemma Exp_iff (Q : Box) (hl : Q.len < J) (x : Pl d) {t : ℝ} (h0 : 0 < t) (h1 : t < J) : ¬ (inS Q x ∧ inT Q J t) ↔ Exp Q J x t := by
  classical
  unfold Exp; rw [not_and_or, inT_iff Q hl h0 h1]
  refine or_congr Iff.rfl ?_
  split_ifs
  · rw [not_or, not_lt, not_lt]; exact and_comm
  · rw [not_and_or, not_lt, not_lt]
/-- the same exterior -/
structure SameE (Q : Box) (J : ℕ) (ω ω' : Hs d) : Prop where
  act : ∀ a, ¬ inA Q J a → (a ∈ acs ω ↔ a ∈ acs ω')
  wd : ∀ x, ¬ seam Q J x → ω.1.2.1 x = ω'.1.2.1 x
  top : ∀ x, inS Q x → vm ω x (mdR J Q.t1) = vm ω' x (mdR J Q.t1)
lemma SameE.symm {Q : Box} {ω ω' : Hs d} (h : SameE Q J ω ω') : SameE Q J ω' ω := ⟨fun a ha => (h.act a ha).symm, fun x hx => (h.wd x hx).symm, fun x hx => (h.top x hx).symm⟩
lemma vm0 {ω : Hs d} (hc : Can J ω) (x : Pl d) : vm ω x 0 = ω.1.2.1 x := vm_none fun j hj => absurd (hc.tm j).1 (not_lt.2 hj.le)
/-- an action with a unit at an exterior point is exterior -/
lemma ext_act {Q : Box} {x : Pl d} {t : ℝ} {a : Ac d} (ha : (tu a x).isSome = true) (h : ¬ (inS Q x ∧ inT Q J t)) : ¬ inA Q J (t, a) := fun q => by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 ha
  exact h ⟨q.2 _ (tu_mem hp), q.1⟩
theorem ext_vl {Q : Box} (hl : Q.len < J) {ω ω' : Hs d} (hc : Can J ω) (hc' : Can J ω') (h : SameE Q J ω ω') {x : Pl d} {t : ℝ} (h0 : 0 ≤ t) (hE : Exp Q J x t) :
    vl ω x t = vl ω' x t ∧ vm ω x t = vm ω' x t := by
  classical
  have b := mdR_pos (J := J) Q.t1
  -- times of actions lie in `(0,J)`
  have mem : ∀ {s : ℝ} {a : Ac d}, (0 < s ∧ s < J → ¬ inA Q J (s, a)) → ((s, a) ∈ acs ω ↔ (s, a) ∈ acs ω') := fun {s a} q =>
    ⟨fun m => by obtain ⟨i, hi⟩ := mem_acs'.1 m; have tm := hc.tm i; rw [show ω.2 i = s from congrArg Prod.fst hi] at tm; exact (h.act _ (q tm)).1 m,
     fun m => by obtain ⟨i, hi⟩ := mem_acs'.1 m; have tm := hc'.tm i; rw [show ω'.2 i = s from congrArg Prod.fst hi] at tm; exact (h.act _ (q tm)).2 m⟩
  have go : ∀ b : ℝ, b ≤ t → vm ω x b = vm ω' x b → (∀ s, b ≤ s → s ≤ t → 0 < s → s < J → Exp Q J x s) → vl ω x t = vl ω' x t ∧ vm ω x t = vm ω' x t := fun b hb e q =>
    ⟨seg_vl hc hc' hb (fun s p p' a ha => mem fun tm => ext_act ha ((Exp_iff Q hl x tm.1 tm.2).2 (q s p p' tm.1 tm.2))) e,
     seg_vm hc hc' hb (fun s p p' a ha => mem fun tm => ext_act ha ((Exp_iff Q hl x tm.1 tm.2).2 (q s p p'.le tm.1 tm.2))) e⟩
  by_cases hS : inS Q x
  swap
  · exact go 0 h0 (by rw [vm0 hc, vm0 hc', h.wd x fun q => hS q.1]) fun s _ _ _ _ => .inl hS
  · have hE' := hE.resolve_left (not_not.2 hS)
    by_cases h' : inT Q J 0
    · rw [if_pos h'] at hE'
      exact go _ hE'.1 (h.top x hS) fun s p p' _ _ => .inr (by rw [if_pos h']; exact ⟨p, p'.trans hE'.2⟩)
    · rw [if_neg h'] at hE'
      rcases hE' with q | q
      · exact go 0 h0 (by rw [vm0 hc, vm0 hc', h.wd x fun q => h' q.2]) fun s _ p' _ _ => .inr (by rw [if_neg h']; exact .inl (p'.trans q))
      · exact go _ q (h.top x hS) fun s p _ _ _ => .inr (by rw [if_neg h']; exact .inr p)
lemma Exp_t0 (Q : Box) (hl : Q.len < J) (x : Pl d) : Exp Q J x (md J Q.t0) := by
  classical
  refine .inr ?_
  rcases arc (J := J) Q hl with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [if_neg h']; exact .inl le_rfl
  · rw [if_pos h']; exact ⟨by linarith, le_rfl⟩
/-- exterior consistency: every unit outside finds its letter, and the path is closed in time off the seam -/
def Bou (Q : Box) (J : ℕ) (ω : Hs d) : Prop := Cons ω (fun x t => ¬ (inS Q x ∧ inT Q J t)) ∧ ∀ x, ¬ seam Q J x → vl ω x J = ω.1.2.1 x
theorem Bou_mono {Q : Box} (hl : Q.len < J) {ω ω' : Hs d} (hc : Can J ω) (hc' : Can J ω') (h : SameE Q J ω ω') (hB : Bou Q J ω) : Bou Q J ω' := by
  classical
  refine ⟨fun i x p hp hx => ?_, fun x hx => ?_⟩
  · have ha : (tu (ω'.1.2.2 i) x).isSome = true := by rw [hp]; rfl
    obtain ⟨j, hj⟩ := mem_acs'.1 ((h.act _ (ext_act ha hx)).2 (mem_acs'.2 ⟨i, rfl⟩))
    have e1 : ω.2 j = ω'.2 i := congrArg Prod.fst hj
    have e2 : ω.1.2.2 j = ω'.1.2.2 i := congrArg Prod.snd hj
    have := hB.1 j x p (by rw [e2]; exact hp) (by rw [e1]; exact hx)
    rw [e1] at this
    rw [← (ext_vl hl hc hc' h (hc'.tm i).1.le ((Exp_iff Q hl x (hc'.tm i).1 (hc'.tm i).2).1 hx)).2, this]
  · have eJ : Exp Q J x J := by
      by_cases hS : inS Q x
      · refine .inr ?_; rw [if_neg fun q => hx ⟨hS, q⟩]; exact .inr (mdR_pos _).2
      · exact .inl hS
    rw [← (ext_vl hl hc hc' h (Nat.cast_nonneg J) eJ).1, ← h.wd x hx]; exact hB.2 x hx
theorem Bou_congr {Q : Box} (hl : Q.len < J) {ω ω' : Hs d} (hc : Can J ω) (hc' : Can J ω') (h : SameE Q J ω ω') : Bou Q J ω ↔ Bou Q J ω' := ⟨Bou_mono hl hc hc' h, Bou_mono hl hc' hc h.symm⟩
/-! ## the exterior weight -/
variable (P : Params) (g : ℝ)
open Classical in
def Dou (Q : Box) (J : ℕ) (ω : Hs d) : ℝ≥0∞ := er ((∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then 1 else am P g (ω.1.2.2 i)) * Real.exp (P.τ * P.μ * ocR J ω fun x t => ¬ (inS Q x ∧ inT Q J t)))
theorem Dou_meas (Q : Box) : Measurable (Dou P g Q J : Hs d → ℝ≥0∞) := by
  have a := prod_meas (d := d) (J := J) Q (fun _ => 1) (am P g)
  have b : Measurable fun ω : Hs d => Real.exp (P.τ * P.μ * ocR J ω fun x t => ¬ (inS Q x ∧ inT Q J t)) := Real.measurable_exp.comp ((ocR_measR _ fun x => (reg_meas Q x).compl).const_mul _)
  have c := Measurable.mul (M := ℝ) a b
  exact ENNReal.measurable_ofReal.comp c
theorem Bou_meas (Q : Box) : MeasurableSet {ω : Hs d | Bou Q J ω} := mand (cons_meas _ fun x => (reg_meas Q x).compl) (mall fun x => mimp _ (clo_ms x _))
lemma ocR_cg {ω ω' : Hs d} {S : Pl d → ℝ → Prop} (h : ∀ (x : Pl d) (t : ℝ), 0 < t → t < J → S x t → vl ω x t = vl ω' x t) : ocR J ω S = ocR J ω' S := by
  classical
  unfold ocR
  refine Finset.sum_congr rfl fun x _ => intervalIntegral.integral_congr_ae ?_
  have : ∀ᵐ t : ℝ, t ≠ J := by simp [ae_iff, measure_singleton]
  filter_upwards [this] with t ht hI
  rw [Set.uIoc_of_le (Nat.cast_nonneg _)] at hI
  by_cases q : S x t
  · rw [if_pos q, if_pos q, h x t hI.1 (lt_of_le_of_ne hI.2 ht) q]
  · rw [if_neg q, if_neg q]
lemma srt_pw {ω : Hs d} (hc : Can J ω) : (acs ω).Pairwise fun a b => key a < key b := List.pairwise_ofFn.2 fun i j hij => hc.ord hij
/-- canonical lists with the same members are equal -/
lemma srt_eq {l l' : List (ℝ × Ac d)} (h : l.Pairwise fun a b => key a < key b) (h' : l'.Pairwise fun a b => key a < key b) (m : ∀ a, a ∈ l ↔ a ∈ l') : l = l' :=
  FH.PD.perm_eq (fun a b p q => absurd p (lt_asymm q)) ((List.perm_ext_iff_of_nodup (h.imp fun q e => (ne_of_lt q) (congrArg key e)) (h'.imp fun q e => (ne_of_lt q) (congrArg key e))).2 m) h h'
theorem Dou_congr {Q : Box} (hl : Q.len < J) {ω ω' : Hs d} (hc : Can J ω) (hc' : Can J ω') (h : SameE Q J ω ω') : Dou P g Q J ω = Dou P g Q J ω' := by
  classical
  let q : ℝ × Ac d → Bool := fun a => decide (¬ inA Q J a)
  have fl : (acs ω).filter q = (acs ω').filter q := srt_eq ((srt_pw hc).filter _) ((srt_pw hc').filter _) fun a => by
    rw [List.mem_filter, List.mem_filter]
    exact ⟨fun m => ⟨(h.act a (of_decide_eq_true m.2)).1 m.1, m.2⟩, fun m => ⟨(h.act a (of_decide_eq_true m.2)).2 m.1, m.2⟩⟩
  have pr : ∀ ω : Hs d, (∏ i, if inA Q J (ω.2 i, ω.1.2.2 i) then 1 else am P g (ω.1.2.2 i)) = (((acs ω).filter q).map fun a => am P g a.2).prod := fun ω => by
    have k : ∀ l : List (ℝ × Ac d), ((l.filter q).map fun a => am P g a.2).prod = (l.map fun a => if inA Q J a then 1 else am P g a.2).prod := fun l => by
      induction l with
      | nil => rfl
      | cons a l ih =>
        by_cases m : inA Q J a
        · rw [List.filter_cons_of_neg (by simp [q, m]), ih, List.map_cons, List.prod_cons, if_pos m, one_mul]
        · rw [List.filter_cons_of_pos (by simp [q, m]), List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, if_neg m]
    rw [k]; unfold acs; rw [List.map_ofFn, List.prod_ofFn]; rfl
  unfold Dou
  rw [pr, pr, fl, ocR_cg fun x t h0 h1 hS => (ext_vl hl hc hc' h h0.le ((Exp_iff Q hl x h0 h1).1 hS)).1]
end FH.R6
#print axioms FH.R6.ext_vl
#print axioms FH.R6.Bou_congr
#print axioms FH.R6.Dou_congr

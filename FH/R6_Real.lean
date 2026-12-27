/-
FH.R6_Real: **every admissible record is the record of a history**: `star Q e` = the exterior actions of `e` with one unit `(x, w₁(x) → w₁(x))` at each site of the base, at a time just before `t_+` and after all other actions before `t_+`.
It is canonical (`star_can`), has the same exterior as every history with record `e` (`star_same`), and has record `e` (`star_ext`) if the exterior path carries the word `w₀` to `t_-`. It is a measurable function of the record (FH.R6_KerM).
Used to write the exterior measure `ρ` of (C1) as a measure on records. No axioms, no `sorry`.
-/
import FH.R6_Out
import FH.R6_C2w
import FH.R6_C2
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
set_option linter.all false
noncomputable section
namespace FH.R6
open FH.PD (key_inj perm_eq mkH_of)
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
lemma mkH_acs (h : Hs d) : mkH h.1.2.1 (acs h) = h := mkH_of _ _
/-! ## histories from lists -/
lemma can_mk {α : Pl d → Letter} {l : List (ℝ × Ac d)} (ndl : l.Nodup) (tm : ∀ a ∈ l, 0 < a.1 ∧ a.1 < J) (g : ∀ a ∈ l, gd a.2) (dj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1) :
    Can J (mkH α (skt l)) := by
  have pm := skt_pm l
  have nd : (skt l).Nodup := pm.nodup_iff.2 ndl
  have st : ∀ i j : Fin (skt l).length, i < j → key ((skt l).get i) < key ((skt l).get j) := fun i j hij => by
    have h := List.pairwise_iff_get.1 (FH.PD.skt_pw l) i j hij
    exact lt_of_le_of_ne h fun q => hij.ne (List.nodup_iff_injective_get.1 nd (key_inj q))
  have mem : ∀ i, (skt l).get i ∈ l := fun i => pm.mem_iff.1 (List.get_mem _ _)
  exact ⟨fun i j hij => st i j hij, fun i => tm _ (mem i), fun i => g _ (mem i), fun i j hij ht => dj _ (mem i) _ (mem j) (fun q => hij (List.nodup_iff_injective_get.1 nd q)) ht⟩
/-! ## the time just before `t_+` -/
open Classical in
/-- lower end of the last arc before `t_+` -/
def lo (Q : Box) (J : ℕ) : ℝ := if inT Q J 0 then 0 else md J Q.t0
lemma lo_lt (Q : Box) (hl : Q.len < J) : 0 ≤ lo Q J ∧ lo Q J < mdR J Q.t1 := by
  classical
  unfold lo
  rcases arc (J := J) Q hl with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [if_neg h']; exact ⟨(md_pos _).1, by have := Q.hlen; linarith⟩
  · rw [if_pos h']; exact ⟨le_rfl, (mdR_pos _).1⟩
/-- last time before `t_+` -/
def la (Q : Box) (J : ℕ) (h : Hs d) : ℝ := (Finset.univ : Finset (Option (Fin h.1.1))).sup' ⟨none, Finset.mem_univ _⟩ fun o => o.elim (lo Q J) fun i => if h.2 i < mdR J Q.t1 then h.2 i else lo Q J
lemma la_ge (Q : Box) (h : Hs d) : lo Q J ≤ la Q J h ∧ ∀ i, h.2 i < mdR J Q.t1 → h.2 i ≤ la Q J h :=
  ⟨Finset.le_sup' (f := fun o : Option (Fin h.1.1) => o.elim (lo Q J) fun i => if h.2 i < mdR J Q.t1 then h.2 i else lo Q J) (Finset.mem_univ none), fun i hi => by
    have := Finset.le_sup' (f := fun o : Option (Fin h.1.1) => o.elim (lo Q J) fun i => if h.2 i < mdR J Q.t1 then h.2 i else lo Q J) (Finset.mem_univ (some i))
    simp only [Option.elim, if_pos hi] at this; exact this⟩
lemma la_lt (Q : Box) (hl : Q.len < J) (h : Hs d) : la Q J h < mdR J Q.t1 := by
  refine (Finset.sup'_lt_iff _).2 fun o _ => ?_
  cases o with
  | none => exact (lo_lt Q hl).2
  | some i => simp only [Option.elim]; split_ifs with q <;> [exact q; exact (lo_lt Q hl).2]
def us (Q : Box) (J : ℕ) (h : Hs d) : ℝ := (la Q J h + mdR J Q.t1) / 2
lemma us_spec (Q : Box) (hl : Q.len < J) (h : Hs d) : (0 < us Q J h ∧ us Q J h < J) ∧ us Q J h < mdR J Q.t1 ∧ inT Q J (us Q J h) ∧ ∀ i, h.2 i < mdR J Q.t1 → h.2 i < us Q J h := by
  classical
  have a := la_ge (J := J) Q h; have b := la_lt (J := J) Q hl h; have c := lo_lt (J := J) Q hl; have e := mdR_pos (J := J) Q.t1
  have h1 : la Q J h < us Q J h ∧ us Q J h < mdR J Q.t1 := by unfold us; constructor <;> linarith
  have h2 : 0 < us Q J h ∧ us Q J h < J := ⟨by linarith [a.1], by linarith⟩
  refine ⟨h2, h1.2, (inT_iff Q hl h2.1 h2.2).2 ?_, fun i hi => (a.2 i hi).trans_lt h1.1⟩
  by_cases q : inT Q J 0
  · rw [if_pos q]; exact .inr h1.2
  · rw [if_neg q]; refine ⟨?_, h1.2⟩
    have := a.1; unfold lo at this; rw [if_neg q] at this; linarith
/-! ## the history -/
/-- the units at the base -/
def uac (x : Pl d) (a : Letter) : Ac d := .inr ([(x, a, a)], some 0, decide ((0:ℤ) ≠ 0))
def bl (Q : Box) (d : ℕ) [NeZero d] : List (Pl d) := (bs Q d).toList
def usl (Q : Box) (J : ℕ) (w1 : Pl d → Letter) (h : Hs d) : List (ℝ × Ac d) := List.ofFn fun i : Fin (bl Q d).length => (us Q J h, uac ((bl Q d).get i) (w1 ((bl Q d).get i)))
def star (Q : Box) (e : ExB d J) : Hs d := mkH e.2.2.1.1.2.1 (skt (acs e.2.2.1 ++ usl Q J e.2.1 e.2.2.1))
lemma mem_usl {Q : Box} {w1 : Pl d → Letter} {h : Hs d} {a} : a ∈ usl Q J w1 h ↔ ∃ x, inS Q x ∧ a = (us Q J h, uac x (w1 x)) := by
  unfold usl; rw [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩; exact ⟨_, mem_bs.1 (Finset.mem_toList.1 (List.get_mem (bl Q d) i)), rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 (Finset.mem_toList.2 (mem_bs.2 hx) : x ∈ bl Q d)
    have hi : (bl Q d).get i = x := hi
    exact ⟨i, by show (us Q J h, uac ((bl Q d).get i) (w1 ((bl Q d).get i))) = _; rw [hi]⟩
lemma acs_star {Q : Box} {e : ExB d J} {a} : a ∈ acs (star Q e) ↔ a ∈ acs e.2.2.1 ∨ a ∈ usl Q J e.2.1 e.2.2.1 := by unfold star; rw [acs_mkH', (skt_pm _).mem_iff, List.mem_append]
variable {Q : Box} {e : ExB d J}
theorem star_can (hl : Q.len < J) (hR : Rok Q e) : Can J (star Q e) := by
  have sp := us_spec (J := J) Q hl e.2.2.1
  have ne : ∀ a ∈ acs e.2.2.1, a.1 ≠ us Q J e.2.2.1 := fun a ha q => by
    obtain ⟨i, rfl⟩ := mem_acs'.1 ha
    have := sp.2.2.2 i (by dsimp only at q; rw [q]; exact sp.2.1)
    exact absurd q this.ne
  have udj : ∀ a ∈ acs e.2.2.1, ∀ b ∈ acs e.2.2.1, a ≠ b → a.1 = b.1 → ∀ u ∈ uo a.2, ∀ v ∈ uo b.2, u.1 ≠ v.1 := fun a ha b hb hab => by
    obtain ⟨i, rfl⟩ := mem_acs'.1 ha; obtain ⟨j, rfl⟩ := mem_acs'.1 hb
    exact fun q => hR.can.dj i j (fun q => hab (by rw [q])) q
  refine can_mk ?_ (fun a ha => ?_) (fun a ha => ?_) fun a ha b hb hab => ?_
  · refine List.nodup_append.2 ⟨(srt_pw hR.can).imp fun q r => (ne_of_lt q) (congrArg key r), ?_, fun a ha b hb q => ?_⟩
    · unfold usl
      refine List.nodup_ofFn.2 fun i j h => ?_
      have h := congrArg Prod.snd h
      simp only [uac, Sum.inr.injEq, Prod.mk.injEq, List.cons.injEq] at h
      exact List.nodup_iff_injective_get.1 (Finset.nodup_toList _) h.1.1.1
    · obtain ⟨x, _, rfl⟩ := mem_usl.1 hb; exact ne a ha (by rw [q])
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨i, rfl⟩ := mem_acs'.1 h; exact hR.can.tm i
    · obtain ⟨x, _, rfl⟩ := mem_usl.1 h; exact sp.1
  · rcases List.mem_append.1 ha with h | h
    · obtain ⟨i, rfl⟩ := mem_acs'.1 h; exact hR.can.gd i
    · obtain ⟨x, _, rfl⟩ := mem_usl.1 h; exact ⟨x, _, _, 0, rfl⟩
  · rcases List.mem_append.1 ha with h | h <;> rcases List.mem_append.1 hb with h' | h'
    · exact udj a h b h' hab
    · obtain ⟨x, _, rfl⟩ := mem_usl.1 h'; exact fun q => absurd q (ne a h)
    · obtain ⟨x, _, rfl⟩ := mem_usl.1 h; exact fun q => absurd q.symm (ne b h')
    · obtain ⟨x, _, rfl⟩ := mem_usl.1 h; obtain ⟨y, _, rfl⟩ := mem_usl.1 h'
      intro _ u hu v hv
      simp only [uac, uo, List.mem_singleton] at hu hv
      subst hu; subst hv
      exact fun (q : x = y) => hab (by rw [q])
lemma us_in (hl : Q.len < J) {w1 : Pl d → Letter} {h : Hs d} {a} (ha : a ∈ usl Q J w1 h) : inA Q J a := by
  obtain ⟨x, hx, rfl⟩ := mem_usl.1 ha
  exact ⟨(us_spec Q hl h).2.2.1, fun u hu => by simp only [uac, uo, List.mem_singleton] at hu; rw [hu]; exact hx⟩
lemma tu_uac (x : Pl d) (a : Letter) : tu (uac x a) x = some (a, a) := by simp [tu, uac, uo]
/-- the word at `t_+` -/
theorem star_top (hl : Q.len < J) (hR : Rok Q e) {x : Pl d} (hx : inS Q x) : vm (star Q e) x (mdR J Q.t1) = e.2.1 x := by
  have sp := us_spec (J := J) Q hl e.2.2.1
  have hc := star_can hl hR
  obtain ⟨i, hi⟩ := mem_acs'.1 ((acs_star (Q := Q) (e := e) (a := (us Q J e.2.2.1, uac x (e.2.1 x)))).2 (.inr (mem_usl.2 ⟨x, hx, rfl⟩)))
  have e1 : (star Q e).2 i = us Q J e.2.2.1 := congrArg Prod.fst hi
  have e2 : (star Q e).1.2.2 i = uac x (e.2.1 x) := congrArg Prod.snd hi
  have hA : At (star Q e) x i := by unfold At; rw [e2, tu_uac]; rfl
  rw [vm_last (by rw [e1]; exact sp.2.1) hA fun j hj ha => ?_]
  · unfold outL; rw [e2, tu_uac]; rfl
  · rcases acs_star.1 (mem_acs'.2 ⟨j, rfl⟩) with h | h
    · obtain ⟨k, hk⟩ := mem_acs'.1 h
      have k1 : e.2.2.1.2 k = (star Q e).2 j := congrArg Prod.fst hk
      exact (can_mono hc (by rw [e1, ← k1]; exact sp.2.2.2 k (by rw [k1]; exact hj))).le
    · obtain ⟨y, _, hk⟩ := mem_usl.1 h
      have k1 : (star Q e).2 j = us Q J e.2.2.1 := congrArg Prod.fst hk
      exact (at_uniq hc (k1.trans e1.symm) ha hA).le
/-! ## histories with a given record -/
lemma ext_acs {ω : Hs d} {G : Finset (MkB d J)} (h : extC Q ω G = e) {a} : a ∈ acs e.2.2.1 ↔ a ∈ acs ω ∧ ¬ inA Q J a := by
  classical
  rw [← h]; unfold extC; dsimp only; rw [acs_mkH', List.mem_filter, decide_eq_true_iff]
theorem star_same (hl : Q.len < J) {ω : Hs d} {G : Finset (MkB d J)} (hR : Rok Q e) (h : extC Q ω G = e) : SameE Q J ω (star Q e) := by
  classical
  refine ⟨fun a ha => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [acs_star, ext_acs h]
    exact ⟨fun m => .inl ⟨m, ha⟩, fun m => m.elim (·.1) fun m => absurd (us_in hl m) ha⟩
  · show _ = e.2.2.1.1.2.1 x
    rw [← h]; exact (if_neg hx).symm
  · rw [star_top hl hR hx, ← h]; exact (if_pos hx).symm
theorem ext_same {ω ω' : Hs d} {G G' : Finset (MkB d J)} (h : extC Q ω G = extC Q ω' G') : SameE Q J ω ω' := by
  classical
  refine ⟨fun a ha => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · have a1 := ext_acs (J := J) (e := extC Q ω G) (a := a) rfl; have a2 := ext_acs (J := J) (e := extC Q ω' G') (a := a) rfl
    rw [h, a2] at a1
    exact ⟨fun m => (a1.2 ⟨m, ha⟩).1, fun m => (a1.1 ⟨m, ha⟩).1⟩
  · have := congrArg (fun e : ExB d J => e.2.2.1.1.2.1 x) h
    exact (if_neg hx).symm.trans (this.trans (if_neg hx))
  · have := congrArg (fun e : ExB d J => e.2.1 x) h
    exact (if_pos hx).symm.trans (this.trans (if_pos hx))
/-- a history with the right exterior actions and words has the record `e` -/
theorem ext_eq {ω : Hs d} (hc : Can J ω) {G : Finset (MkB d J)} (hR : Rok Q e) (ha : ∀ a, ¬ inA Q J a → (a ∈ acs ω ↔ a ∈ acs e.2.2.1)) (hw : ∀ x, ¬ seam Q J x → ω.1.2.1 x = e.2.2.1.1.2.1 x)
    (h0 : ∀ x, inS Q x → vl ω x (md J Q.t0) = e.1 x ∧ vm ω x (mdR J Q.t1) = e.2.1 x) (hG : (open Classical in G.filter fun z => ¬ 0 < dep Q z.cell) = e.2.2.2) : extC Q ω G = e := by
  classical
  have p1 : (fun x => if inS Q x then vl ω x (md J Q.t0) else .e) = e.1 := funext fun x => by
    by_cases q : inS Q x
    · rw [if_pos q]; exact (h0 x q).1
    · rw [if_neg q]; exact (hR.w0 x q).1.symm
  have p2 : (fun x => if inS Q x then vm ω x (mdR J Q.t1) else .e) = e.2.1 := funext fun x => by
    by_cases q : inS Q x
    · rw [if_pos q]; exact (h0 x q).2
    · rw [if_neg q]; exact (hR.w0 x q).2.symm
  have p3 : (fun x => if seam Q J x then .e else ω.1.2.1 x) = e.2.2.1.1.2.1 := funext fun x => by
    by_cases q : seam Q J x
    · rw [if_pos q]; exact (hR.sm x q).symm
    · rw [if_neg q]; exact hw x q
  have p4 : (acs ω).filter (fun a => ¬ inA Q J a) = acs e.2.2.1 := srt_eq ((srt_pw hc).filter _) (srt_pw hR.can) fun a => by
    rw [List.mem_filter, decide_eq_true_iff]
    exact ⟨fun m => (ha a m.2).1 m.1, fun m => ⟨(ha a (hR.out a m)).2 m, hR.out a m⟩⟩
  unfold extC; rw [p1, p2, p3, p4, mkH_acs, hG]
/-- the exterior path of the record is consistent, closed off the seam, and carries `w₀` to `t_-` -/
def Aok (Q : Box) (J : ℕ) [NeZero J] (e : ExB d J) : Prop := Rok Q e ∧ (∀ x, inS Q x → vl (star Q e) x (md J Q.t0) = e.1 x) ∧ Bou Q J (star Q e)
theorem star_ext (hl : Q.len < J) (hA : Aok Q J e) {G : Finset (MkB d J)} (hG : (open Classical in G.filter fun z => ¬ 0 < dep Q z.cell) = e.2.2.2) : extC Q (star Q e) G = e :=
  ext_eq (star_can hl hA.1) hA.1 (fun a ha => by rw [acs_star]; exact ⟨fun m => m.elim id fun m => absurd (us_in hl m) ha, .inl⟩) (fun _ _ => rfl) (fun x hx => ⟨hA.2.1 x hx, star_top hl hA.1 hx⟩) hG
/-- for a history with record `e`: `Aok e` = exterior consistency of the history -/
theorem Aok_iff (hl : Q.len < J) {ω : Hs d} (hc : Can J ω) {G : Finset (MkB d J)} (hR : Rok Q e) (h : extC Q ω G = e) : Aok Q J e ↔ Bou Q J ω := by
  classical
  have s := star_same hl hR h; have hc' := star_can hl hR
  rw [Bou_congr hl hc hc' s]
  refine ⟨fun a => a.2.2, fun a => ⟨hR, fun x hx => ?_, a⟩⟩
  rw [← (ext_vl hl hc hc' s (md_pos _).1 (Exp_t0 Q hl x)).1, ← h]; exact (if_pos hx).symm
end FH.R6
#print axioms FH.R6.star_can
#print axioms FH.R6.star_same
#print axioms FH.R6.star_ext
#print axioms FH.R6.Aok_iff

/-
The wall record of a cube is translated by the shift between two tiles, and
admission agrees on both sides.
-/
import FH.CT_Slide
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
open FH.P84S (sideOf outsideAt oneSite oneUnit cutHalf unit_empty flat_perm)
open FH.RiskH.Translate (move tag)
variable {L : ℕ}
namespace Tile
variable {A : Tile d J L} {B : Tile e K L}
variable {Q Q' : Box} {X : Finset (RC d J)} {ω : HB d J} {ω' : HB e K}
  {G₁ : Finset (MkB d J)} {G₂ : Finset (MkB e K)} {z : Site} {a : Ac d}
open Classical

def portion (J : ℕ) (Q : Box) (r : ℝ × Ac d) : List Action :=
  if inT Q J r.1 ∧ isMk r.2 = false then
    (uo r.2).flatMap (oneUnit Q r.2 (Q.t0+Q.len/2 + cdf J (r.1 - (Q.t0+Q.len/2)))) else []

lemma wall_acts (Q : Box) (w : ExB d J) : (rcB Q w).acts = (acs w.2.2.1).flatMap (portion J Q) := by
  unfold rcB recT portion
  dsimp only
  refine List.flatMap_congr fun r _ => ?_
  split
  · refine List.flatMap_congr fun u _ => List.flatMap_congr fun z _ => ?_
    unfold oneSite sideOf P84S.gate outsideAt
    dsimp only [P84S.step]
    split_ifs <;> rfl
  · rfl

lemma wall_half (Q : Box) (w : ExB d J) : ∀ a ∈ (rcB Q w).acts, a.kind = .half := by
  intro a ha
  rw [wall_acts] at ha
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.1 ha
  unfold portion at hr
  split at hr
  · obtain ⟨u,_,hu⟩ := List.mem_flatMap.1 hr
    obtain ⟨z,_,hz⟩ := List.mem_flatMap.1 hu
    obtain ⟨f,_,rfl⟩ := List.mem_map.1 hz
    rfl
  · cases hr

def relevant (Q : Box) (r : ℝ × Ac d) : Prop :=
  (Q.t0 < r.1 ∧ r.1 < Q.t1) ∧ ∃ u ∈ uo r.2, inS Q u.1

def focus (Q : Box) (ω : HB d J) (G₁ : Finset (MkB d J)) :=
  (acs (extC Q ω.1 G₁).2.2.1).filter fun a => decide (relevant Q a)

lemma focus_mem {r} : r ∈ focus Q ω G₁ ↔ (r ∈ acs ω.1 ∧ ¬ inA Q J r) ∧ relevant Q r := by
  simp only [focus,List.mem_filter,decide_eq_true_eq,ext_acs rfl]

namespace Inner
variable (h : A.Inner Q)
include h

lemma idle {r : ℝ × Ac d} (hr : r ∈ acs ω.1) (n : ¬ relevant Q r) : portion J Q r = [] := by
  unfold portion
  split
  · rename_i v
    have g := good ω.2 hr
    refine List.flatMap_eq_nil_iff.2 fun u hu => unit_empty _ _ _ fun s => n ⟨?_,u,hu,s⟩
    exact (h.in_time' ⟨g.1,g.2.1⟩).1 v.1
  · rfl

lemma focus_acts (G₁ : Finset (MkB d J)) :
    (rcB Q (extC Q ω.1 G₁)).acts = (focus Q ω G₁).flatMap (portion J Q) := by
  rw [wall_acts]
  unfold focus
  have k : ∀ l : List (ℝ × Ac d), (∀ a ∈ l, a ∈ acs ω.1) →
      l.flatMap (portion J Q) = (l.filter fun a => decide (relevant Q a)).flatMap (portion J Q) := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons a l ih =>
      intro hq
      have hl := ih fun b hb => hq b (List.mem_cons_of_mem _ hb)
      by_cases w : relevant Q a
      · rw [List.filter_cons_of_pos (by simpa using w),List.flatMap_cons,List.flatMap_cons,hl]
      · rw [List.filter_cons_of_neg (by simpa using w),List.flatMap_cons,
          h.idle (hq a List.mem_cons_self) w,hl,List.nil_append]
  exact k _ fun a ha => ((ext_acs rfl).1 ha).1

lemma sizes : Q.L1 ≤ d ∧ Q.L2 ≤ d := by
  have b := A.s.bounds
  have x := h.x.len; have y := h.y.len
  constructor
  · exact_mod_cast (show (Q.L1:ℝ) ≤ d by linarith)
  · exact_mod_cast (show (Q.L2:ℝ) ≤ d by linarith)

lemma range (hz : z ∈ Q.sites) : ((A.s.o:ℤ)-L ≤ z.1 ∧ z.1 ≤ A.s.o+2*L) ∧
    ((A.s.o:ℤ)-L ≤ z.2 ∧ z.2 ≤ A.s.o+2*L) := by
  simp only [Box.sites,Finset.mem_product,Finset.mem_Ico] at hz
  have xl := h.x.left; have xr := h.x.right
  have yl := h.y.left; have yr := h.y.right
  unfold center at xl xr yl yr; dsimp only at xl xr yl yr
  have a₁ : (Q.x1:ℝ) ≤ z.1 := by exact_mod_cast hz.1.1
  have a₂ : (z.1:ℝ)+1 ≤ Q.x1+Q.L1 := by exact_mod_cast hz.1.2
  have a₃ : (Q.x2:ℝ) ≤ z.2 := by exact_mod_cast hz.2.1
  have a₄ : (z.2:ℝ)+1 ≤ Q.x2+Q.L2 := by exact_mod_cast hz.2.2
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact_mod_cast (show (A.s.o:ℝ)-L ≤ z.1 by linarith)
  · exact_mod_cast (show (z.1:ℝ) ≤ A.s.o+2*L by linarith)
  · exact_mod_cast (show (A.s.o:ℝ)-L ≤ z.2 by linarith)
  · exact_mod_cast (show (z.2:ℝ) ≤ A.s.o+2*L by linarith)

lemma deep_step (hz : z ∈ Q.sites) (f : Face) : A.Deep (P84S.step z f) := by
  have := h.range hz; have := A.s.big
  cases f <;> simp only [P84S.step,Deep,Axis.Pad] <;> omega

lemma deep_site (hz : z ∈ Q.sites) : A.Deep z := by
  have := h.range hz; have := A.s.big
  simp only [Deep,Axis.Pad]; omega

lemma site_mem (B : Tile e K L) (z : Site) : z + A.shift B ∈ (A.box B Q).sites ↔ z ∈ Q.sites := by
  simp only [box,SY.shiftBox,Box.sites,Finset.mem_product,Finset.mem_Ico,Prod.fst_add,Prod.snd_add]
  omega

lemma outside (B : Tile e K L) (s : A.Safe a) (hz : A.Deep z) :
    outsideAt (A.box B Q) (A.act B a) (z + A.shift B) ↔ outsideAt Q a z := by
  unfold outsideAt
  rw [h.site_mem,s.units B,← hz.xy B]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_,m,q,n⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 m
    refine ⟨v,hv,?_,fun w => n ((h.base_map B (s v hv)).2 w)⟩
    have := congrArg (B.s.xy A.s) q
    change B.s.xy A.s (A.s.xy B.s v.1) = _ at this
    rwa [xy_back B (s v hv),xy_back B hz.site] at this
  · rintro ⟨v,hv,q,n⟩
    exact ⟨_,List.mem_map_of_mem hv,congrArg (A.s.xy B.s) q,fun w => n ((h.base_map B (s v hv)).1 w)⟩

lemma side (B : Tile e K L) (s : A.Safe a) (hz : z ∈ Q.sites) :
    sideOf (A.box B Q) (A.act B a) (z + A.shift B) = sideOf Q a z := by
  have k : ∀ f, P84S.step (z + A.shift B) f = P84S.step z f + A.shift B := by
    intro f; cases f <;> refine Prod.ext ?_ ?_ <;> simp only [P84S.step,Prod.fst_add,Prod.snd_add] <;> ring
  unfold sideOf P84S.gate
  simp only [k,h.outside B s (h.deep_step hz _)]

omit h in
lemma half_move (B : Tile e K L) (t : ℝ) (u : Pl d × Letter × Letter) (z : Site) (f : Face) :
    cutHalf (t + A.t.off B.t) (A.single B u) (z + A.shift B) f =
      move (A.shift B) (A.t.off B.t) (cutHalf t u z f) := by
  cases f <;> simp [cutHalf,move,tag,faceFoot,single]

lemma one_unit (B : Tile e K L) (s : A.Safe a) (t : ℝ) {u} (hu : u ∈ uo a) :
    oneUnit (A.box B Q) (A.act B a) (t + A.t.off B.t) (A.single B u) =
      (oneUnit Q a t u).map (move (A.shift B) (A.t.off B.t)) := by
  by_cases i : inS Q u.1
  · obtain ⟨z,hz,q⟩ := (inS_iff Q _).1 i
    have hz' := (h.site_mem B z).2 hz
    have q' : tp e (z + A.shift B) = (A.single B u).1 := by
      rw [← (h.deep_site hz).xy B,q]; rfl
    unfold oneUnit
    rw [← q',← q,filt_one Q h.sizes.1 h.sizes.2 hz,
      filt_one _ (h.shifted B).sizes.1 (h.shifted B).sizes.2 hz']
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
    unfold oneSite
    rw [h.side B s hz,List.map_map]
    exact List.map_congr_left fun f _ => half_move B t u z f
  · have i' : ¬ inS (A.box B Q) (A.single B u).1 := fun w => i ((h.base_map B (s u hu)).1 w)
    rw [unit_empty _ _ _ i,unit_empty _ _ _ i',List.map_nil]

lemma raw {t : ℝ} (g : Q.t0 < t ∧ t < Q.t1) : Q.t0+Q.len/2 + cdf J (t - (Q.t0+Q.len/2)) = t := by
  have := h.t.diff (h.t.wide (x:=t) (by
    unfold center Box.t1 at *; dsimp only; rw [abs_le]; constructor <;> linarith [g.1,g.2]))
  unfold center at this; dsimp only at this
  rw [this]; ring

lemma portion_eq (B : Tile e K L) {r : ℝ × Ac d} (s : A.Safe r.2) (w : relevant Q r) :
    portion K (A.box B Q) (A.tick B r) = (portion J Q r).map (move (A.shift B) (A.t.off B.t)) := by
  have g := h.time_dom ⟨w.1.1.le,w.1.2.le⟩
  have g' := h.slide_dom B ⟨w.1.1.le,w.1.2.le⟩
  have i := (h.in_time' g).2 w.1
  have i' : inT (A.box B Q) K (A.tick B r).1 := (h.time_map B g g').2 i
  have w' : (A.box B Q).t0 < (A.tick B r).1 ∧ (A.tick B r).1 < (A.box B Q).t1 := ((h.shifted B).in_time' g').1 i'
  unfold portion
  rw [(h.shifted B).raw w',h.raw w.1]
  simp only [i,i',true_and]
  change (if isMk (A.act B r.2) = false then (uo (A.act B r.2)).flatMap
    (oneUnit _ (A.act B r.2) (r.1 + _)) else []) = _
  rw [marker,s.units B]
  split
  · rw [List.flatMap_map,List.map_flatMap]
    exact List.flatMap_congr fun u hu => h.one_unit B s r.1 hu
  · rfl
end Inner

section
variable (r : A.Rel B X ω.1 ω'.1) (q : A.CR B Q Q') (s : cls' Q ⊆ X)
include r q s

lemma focus_send {b} (m : b ∈ focus Q ω G₁) : A.Safe b.2 ∧ A.tick B b ∈ focus Q' ω' G₂ := by
  obtain ⟨⟨m,n⟩,t,u,hu,hs⟩ := focus_mem.1 m
  have g := q.1.time_dom ⟨t.1.le,t.2.le⟩
  have g' := q.1.slide_dom B ⟨t.1.le,t.2.le⟩
  obtain ⟨sf,z⟩ := (r.fwd u.1 b.1 g.1 g.2 (s (q.1.cell_in hs ⟨t.1.le,t.2.le⟩))).2 b.2 ⟨u,hu,rfl⟩ m
  refine ⟨sf,focus_mem.2 ⟨⟨z,?_⟩,?_⟩⟩
  · rw [q.2.2]; exact fun w => n ((q.1.inner_act B sf g g').1 w)
  · rw [q.2.2]
    refine ⟨((q.1.shifted B).in_time' g').1 ((q.1.time_map B g g').2 ((q.1.in_time' g).2 t)),A.single B u,?_,?_⟩
    · change _ ∈ uo (A.act B b.2)
      rw [sf.units B]; exact List.mem_map_of_mem hu
    · exact (q.1.base_map B (sf u hu)).2 hs

lemma focus_perm (G₁ : Finset (MkB d J)) (G₂ : Finset (MkB e K)) :
    (focus Q' ω' G₂).Perm ((focus Q ω G₁).map (A.tick B)) := by
  have nd : (focus Q ω G₁).Nodup := (unique (Rok_ext Q ω G₁).can).filter _
  have nd' : (focus Q' ω' G₂).Nodup := (unique (Rok_ext Q' ω' G₂).can).filter _
  have s' : cls' Q' ⊆ X.image (A.gate B).phi := by rw [q.cell.2]; exact Finset.image_subset_image s
  refine (List.perm_ext_iff_of_nodup nd' (tick_inj (fun b m => (focus_send (G₂:=G₂) r q s m).1) nd)).2 ?_
  intro b
  constructor
  · intro m
    obtain ⟨sf,z⟩ := focus_send (G₂:=G₁) r.symm q.symm s' m
    exact List.mem_map.2 ⟨_,z,tick_back A sf⟩
  · intro m
    obtain ⟨c,hc,rfl⟩ := List.mem_map.1 m
    exact (focus_send r q s hc).2

theorem wall_moved (G₁ : Finset (MkB d J)) (G₂ : Finset (MkB e K)) :
    (rcB Q' (extC Q' ω'.1 G₂)).acts.Perm
      ((rcB Q (extC Q ω.1 G₁)).acts.map (move (A.shift B) (A.t.off B.t))) := by
  rw [q.1.focus_acts,q.symm.1.focus_acts]
  refine (List.Perm.flatMap_right _ (focus_perm r q s G₁ G₂)).trans ?_
  rw [List.flatMap_map,List.map_flatMap]
  refine List.Perm.of_eq (List.flatMap_congr fun b hb => ?_)
  rw [q.2.2]
  exact q.1.portion_eq B (focus_send (G₂:=G₂) r q s hb).1 (focus_mem.1 hb).2

theorem wall_words (G₁ : Finset (MkB d J)) (G₂ : Finset (MkB e K)) (z : Site) :
    (rcB Q' (extC Q' ω'.1 G₂)).wlo (z + A.shift B) = (rcB Q (extC Q ω.1 G₁)).wlo z ∧
    (rcB Q' (extC Q' ω'.1 G₂)).whi (z + A.shift B) = (rcB Q (extC Q ω.1 G₁)).whi z := by
  have i := q.1
  have i' := q.symm.1
  have mz : z + A.shift B ∈ Q'.sites ↔ z ∈ Q.sites := by rw [q.2.2]; exact i.site_mem B z
  simp only [rcB,recT,mz]
  by_cases hz : z ∈ Q.sites
  · have hx : inS Q (tp d z) := (inS_iff Q _).2 ⟨z,hz,rfl⟩
    have hx' : inS Q' (tp e (z + A.shift B)) := (inS_iff Q' _).2 ⟨_,mz.2 hz,rfl⟩
    have e₀ : Q'.t0 = Q.t0 + A.t.off B.t := by rw [q.2.2]; exact (i.starts B).1
    have e₁ : Q'.t1 = Q.t1 + A.t.off B.t := by rw [q.2.2]; exact (i.starts B).2
    simp only [hz,if_true,extC,if_pos hx,if_pos hx',i.md_start,i.md_stop,i'.md_start,i'.md_stop]
    rw [← (i.deep_site hz).xy B,e₀,e₁]
    have w : ∀ t, Q.t0 ≤ t ∧ t ≤ Q.t1 → vl ω.1 (tp d z) t = vl ω'.1 (A.s.xy B.s (tp d z)) (t+A.t.off B.t) :=
      fun t g => r.word (i.time_dom g).1 (i.time_dom g).2 (s (i.cell_in hx g))
    exact ⟨(w _ ⟨le_rfl,i.ends.2.1.le⟩).symm,
      (vm_transfer i.ends.2.1 fun _ p k => w _ ⟨p.le,k.le⟩).symm⟩
  · simp [hz]

theorem wall_admitted {P : Params} {H : ℝ≥0∞} (G₁ : Finset (MkB d J)) (G₂ : Finset (MkB e K)) :
    Admitted P H Q (rcB Q (extC Q ω.1 G₁)) ↔ Admitted P H Q' (rcB Q' (extC Q' ω'.1 G₂)) := by
  have := slide_admitted (P:=P) (H:=H) (Q:=Q) (A.shift B) (A.t.off B.t)
    (fun z => (wall_words r q s G₁ G₂ z).1) (fun z => (wall_words r q s G₁ G₂ z).2)
    (wall_half _ _) (wall_moved r q s G₁ G₂)
  rw [this,q.2.2]; rfl
end
end Tile
#print axioms Tile.wall_admitted
end FH.CT

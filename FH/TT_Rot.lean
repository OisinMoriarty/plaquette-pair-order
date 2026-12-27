/-
TT: the global relation between a closed torus history and its translate by (w,-c), and its
construction. The clock is cut at c; the word at the new time 0 is the word at c.
-/
import FH.TT_Act
import FH.CT_Evolution
import FH.CT_Clean
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FH.CT.Tile (Stamp stamp_vl vm_transfer unique)
variable {d J : ℕ} [NeZero d] [NeZero J] {w : Site} {c : Fin (J+1)} {ω ω' : Hs d} {x : Pl d} {t : ℝ}

theorem Jpos : (0:ℝ) < J := by exact_mod_cast NeZero.pos J
theorem cle (c : Fin (J+1)) : (c.val:ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.1 c.isLt
theorem c0 (c : Fin (J+1)) : (0:ℝ) ≤ c.val := Nat.cast_nonneg _

/-- ω' is the translate of ω -/
structure Rot (w : Site) (c : Fin (J+1)) (ω ω' : Hs d) : Prop where
  can : Can J ω
  can' : Can J ω'
  clo : ∀ x, vl ω x J = ω.1.2.1 x
  clo' : ∀ x, vl ω' x J = ω'.1.2.1 x
  no : ∀ a ∈ acs ω, a.1 ≠ c.val
  no' : ∀ a ∈ acs ω', a.1 ≠ (other c).val
  act : ∀ a : ℝ × Ac d, 0 ≤ a.1 → a.1 < J → (a ∈ acs ω ↔ tk w c a ∈ acs ω')
  vl : ∀ x (t : ℝ), 0 ≤ t → t < J → vl ω' (mv w x) (turn c t) = vl ω x t

theorem tm (h : Can J ω) {a} (m : a ∈ acs ω) : 0 < a.1 ∧ a.1 < J := by
  obtain ⟨i,rfl⟩ := mem_acs'.1 m
  exact h.tm i
theorem gda (h : Can J ω) {a} (m : a ∈ acs ω) : gd a.2 := by
  obtain ⟨i,rfl⟩ := mem_acs'.1 m
  exact h.gd i
theorem vl0 (h : Can J ω) (x : Pl d) : PA.vl ω x 0 = ω.1.2.1 x :=
  vl_none fun i hi => absurd (h.tm i).1 hi.not_gt

theorem Rot.symm (h : Rot w c ω ω') : Rot (-w) (other c) ω' ω where
  can := h.can'
  can' := h.can
  clo := h.clo'
  clo' := h.clo
  no := h.no'
  no' := by rw [other_other]; exact h.no
  act a h₀ h₁ := by
    have m := turn_mem (other c) ⟨h₀,h₁⟩
    have e : tk w c (tk (-w) (other c) a) = a := by
      have := tk_back (-w) (other c) (a:=a) ⟨h₀,h₁⟩
      simpa using this
    rw [h.act (tk (-w) (other c) a) m.1 m.2,e]
  vl x t h₀ h₁ := by
    have m := turn_mem (other c) ⟨h₀,h₁⟩
    have := h.vl (mv (-w) x) _ m.1 m.2
    have e := turn_back (other c) ⟨h₀,h₁⟩
    rw [other_other] at e
    rw [mv_mv',e] at this
    exact this.symm

/-- the stamps of the two histories correspond -/
theorem stamps {s k : ℝ} (h₀ : 0 ≤ s) (h₁ : s < J) (hk : turn c s = k)
    (act : ∀ a : ℝ × Ac d, 0 ≤ a.1 → a.1 < J → (a ∈ acs ω ↔ tk w c a ∈ acs ω')) (l : Letter) :
    Stamp ω x s l ↔ Stamp ω' (mv w x) k l := by
  subst hk
  rw [Stamp.act_iff,Stamp.act_iff]
  constructor
  · rintro ⟨a,m,⟨u,hu,rfl⟩,q⟩
    exact ⟨ac w a,(act (s,a) h₀ h₁).1 m,⟨one w u,mem_uo.2 hu,rfl⟩,by rw [tu_ac]; exact q⟩
  · rintro ⟨a,m,⟨u,hu,e⟩,q⟩
    have b := ac_back' w a
    refine ⟨ac (-w) a,(act (s,ac (-w) a) h₀ h₁).2 (by change (_,ac w _) ∈ _; rw [b]; exact m),
      ⟨one (-w) u,mem_uo.2 hu,?_⟩,?_⟩
    · change mv (-w) u.1 = x
      rw [e,mv_mv]
    · rw [← b,tu_ac] at q; exact q

theorem no_stamp {s : ℝ} (h : ∀ a ∈ acs ω, a.1 ≠ s) (l : Letter) : ¬ Stamp ω x s l := by
  rintro ⟨i,e,_⟩
  exact h _ (mem_acs'.2 ⟨i,rfl⟩) e

/-- the two pieces of a translated path -/
theorem pieces (can : Can J ω) (can' : Can J ω') (clo : ∀ x, vl ω x J = ω.1.2.1 x)
    (no : ∀ a ∈ acs ω, a.1 ≠ c.val) (no' : ∀ a ∈ acs ω', a.1 ≠ (other c).val)
    (act : ∀ a : ℝ × Ac d, 0 ≤ a.1 → a.1 < J → (a ∈ acs ω ↔ tk w c a ∈ acs ω'))
    (wd : ω'.1.2.1 (mv w x) = vl ω x c.val) :
    (∀ t : ℝ, (c.val:ℝ) ≤ t → t ≤ J → PA.vl ω' (mv w x) (t-c.val) = PA.vl ω x t) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ (c.val:ℝ) → PA.vl ω' (mv w x) (t+(other c).val) = PA.vl ω x t) := by
  have st := split_time c
  have hJ : ∀ {η : Hs d}, Can J η → ∀ a ∈ acs η, a.1 ≠ J := fun h a m => (tm h m).2.ne
  have A : ∀ t : ℝ, (c.val:ℝ) ≤ t → t ≤ J → PA.vl ω' (mv w x) (t-c.val) = PA.vl ω x t := by
    intro t h₀ h₁
    refine (stamp_vl can can' h₀ (k:=-(c.val:ℝ)) ?_ fun s p q l => ?_).symm
    · rw [add_neg_cancel,vl0 can',wd]
    · rcases (q.trans h₁).eq_or_lt with e|e
      · refine iff_of_false (no_stamp (by rw [e]; exact hJ can) l) (no_stamp ?_ l)
        rw [show s + -(c.val:ℝ) = (other c).val by linarith]; exact no'
      · exact stamps ((c0 c).trans p.le) e (if_neg (not_lt.2 p.le)) act l
  refine ⟨A,fun t h₀ h₁ => ?_⟩
  refine (stamp_vl can can' h₀ ?_ fun s p q l => ?_).symm
  · rw [vl0 can,← clo,← A J (cle c) le_rfl]; congr 1; linarith
  · rcases (q.trans h₁).eq_or_lt with e|e
    · refine iff_of_false (no_stamp (by rw [e]; exact no) l) (no_stamp ?_ l)
      rw [show s + (other c).val = (J:ℝ) by linarith]; exact hJ can'
    · exact stamps p.le (e.trans_le (cle c)) (if_pos e) act l

theorem Rot.of (can : Can J ω) (can' : Can J ω') (clo : ∀ x, PA.vl ω x J = ω.1.2.1 x)
    (no : ∀ a ∈ acs ω, a.1 ≠ c.val) (no' : ∀ a ∈ acs ω', a.1 ≠ (other c).val)
    (act : ∀ a : ℝ × Ac d, 0 ≤ a.1 → a.1 < J → (a ∈ acs ω ↔ tk w c a ∈ acs ω'))
    (wd : ∀ x, ω'.1.2.1 (mv w x) = PA.vl ω x c.val) : Rot w c ω ω' := by
  refine ⟨can,can',clo,fun y => ?_,no,no',act,fun x t h₀ h₁ => ?_⟩
  · obtain ⟨x,rfl⟩ := (mv w).surjective y
    have := (pieces can can' clo no no' act (wd x)).2 _ (c0 c) le_rfl
    rw [split_time c] at this
    rw [this,wd]
  · obtain ⟨a,b⟩ := pieces can can' clo no no' act (wd x)
    unfold turn
    split_ifs with q
    · exact b t h₀ q.le
    · exact a t (not_lt.1 q) h₁.le

/-- the time map for left limits, on (0,J] -/
def turnR (c : Fin (J+1)) (t : ℝ) := if t ≤ c.val then t + (other c).val else t - c.val
theorem Rot.vm (h : Rot w c ω ω') (x : Pl d) {t : ℝ} (h₀ : 0 < t) (h₁ : t ≤ J) :
    PA.vm ω' (mv w x) (turnR c t) = PA.vm ω x t := by
  unfold turnR
  split_ifs with q
  · refine (vm_transfer h₀ fun s p r => ?_).symm
    have := h.vl x s p.le (r.trans_le h₁)
    rw [turn,if_pos (r.trans_le q)] at this
    exact this.symm
  · refine (vm_transfer (not_le.1 q) (k:=-(c.val:ℝ)) fun s p r => ?_).symm
    have := h.vl x s ((c0 c).trans p.le) (r.trans_le h₁)
    rw [turn,if_neg (not_lt.2 p.le)] at this
    exact this.symm

theorem Rot.word (h : Rot w c ω ω') (x : Pl d) : ω'.1.2.1 (mv w x) = PA.vl ω x c.val := by
  rw [← vl0 h.can']
  rcases (cle c).lt_or_eq with e|e
  · have := h.vl x _ (c0 c) e
    rwa [turn,if_neg (lt_irrefl _),sub_self] at this
  · rw [e,h.clo,← vl0 h.can]
    have := h.vl x 0 le_rfl Jpos
    have o : ((other c).val:ℝ) = 0 := by linarith [split_time c]
    rwa [turn,if_pos (by rw [e]; exact Jpos),o,add_zero] at this

/-- closed histories without action at the cut -/
def Reg (c : Fin (J+1)) (ω : Hs d) : Prop := (∀ x, PA.vl ω x J = ω.1.2.1 x) ∧ ∀ a ∈ acs ω, a.1 ≠ c.val

/-- the translated history -/
def rot (w : Site) (c : Fin (J+1)) (ω : Hs d) : Hs d :=
  mkH (fun y => PA.vl ω (mv (-w) y) c.val) (skt ((acs ω).map (tk w c)))

theorem mem_rot {a} : a ∈ acs (rot w c ω) ↔ ∃ b ∈ acs ω, tk w c b = a := by
  unfold rot
  rw [acs_mkH',(skt_pm _).mem_iff,List.mem_map]

theorem turn_pos (c : Fin (J+1)) (h₀ : 0 < t) (h₁ : t < J) (n : t ≠ c.val) : 0 < turn c t := by
  refine lt_of_le_of_ne (turn_mem c ⟨h₀.le,h₁⟩).1 fun e => ?_
  have := split_time c
  unfold turn at e
  split_ifs at e with q
  · have := Nat.cast_nonneg (α:=ℝ) (other c).val; linarith
  · exact n (by linarith)
theorem turn_ne (c : Fin (J+1)) (h₀ : 0 < t) (h₁ : t < J) : turn c t ≠ (other c).val := by
  have := split_time c
  unfold turn
  split_ifs with q
  · intro e; linarith
  · intro e; linarith

theorem rot_rot (can : Can J ω) (r : Reg c ω) : Rot w c ω (rot w c ω) := by
  have can' : Can J (rot w c ω) := by
    refine can_mk ?_ ?_ ?_ ?_
    · refine List.Nodup.map_on ?_ (unique can)
      intro a ha b hb e
      have u := congrArg (tk (-w) (other c)) e
      have ta := tm can ha; have tb := tm can hb
      rwa [tk_back w c ⟨ta.1.le,ta.2⟩,tk_back w c ⟨tb.1.le,tb.2⟩] at u
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha
      have t := tm can hb
      exact ⟨turn_pos c t.1 t.2 (r.2 b hb),(turn_mem c ⟨t.1.le,t.2⟩).2⟩
    · intro a ha
      obtain ⟨b,hb,rfl⟩ := List.mem_map.1 ha
      exact gd_ac (gda can hb)
    · intro a₀ ha₀ b₀ hb₀ n e
      obtain ⟨a,ha,rfl⟩ := List.mem_map.1 ha₀
      obtain ⟨b,hb,rfl⟩ := List.mem_map.1 hb₀
      have ta := tm can ha; have tb := tm can hb
      have e' := turn_inj c ⟨ta.1.le,ta.2⟩ ⟨tb.1.le,tb.2⟩ e
      have dj := FH.CT.Tile.distinct can ha hb (fun q => n (by rw [q])) e'
      rw [show (tk w c a).2 = ac w a.2 from rfl,show (tk w c b).2 = ac w b.2 from rfl]
      refine all_uo.2 fun u hu => all_uo.2 fun v hv q => dj u hu v hv ((mv w).injective q)
  refine Rot.of can can' r.1 r.2 ?_ ?_ ?_
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_rot.1 ha
    have t := tm can hb
    exact turn_ne c t.1 t.2
  · intro a h₀ h₁
    rw [mem_rot]
    refine ⟨fun m => ⟨a,m,rfl⟩,?_⟩
    rintro ⟨b,hb,e⟩
    have u := congrArg (tk (-w) (other c)) e
    have t := tm can hb
    rw [tk_back w c ⟨t.1.le,t.2⟩,tk_back w c ⟨h₀,h₁⟩] at u
    rwa [← u]
  · intro x
    change PA.vl ω (mv (-w) (mv w x)) _ = _
    rw [mv_mv]

/-- canonical histories with the same word and actions are equal -/
theorem can_eq (h : Can J ω) (h' : Can J ω') (wd : ω.1.2.1 = ω'.1.2.1)
    (m : ∀ a, a ∈ acs ω ↔ a ∈ acs ω') : ω = ω' := by
  have e := srt_eq (srt_pw h) (srt_pw h') m
  have k : ∀ η : Hs d, mkH η.1.2.1 (acs η) = η := by
    rintro ⟨⟨n,α,a⟩,t⟩
    unfold acs
    exact FH.PD.mkH_of α _
  rw [← k ω,← k ω',e,wd]

theorem Rot.uniq {ν : Hs d} (h : Rot w c ω ω') (h' : Rot w c ω ν) : ω' = ν := by
  refine can_eq h.can' h'.can' (funext fun y => ?_) fun a => ?_
  · obtain ⟨x,rfl⟩ := (mv w).surjective y
    rw [h.word,h'.word]
  · have key : ∀ {η ζ : Hs d}, Rot w c ω η → Rot w c ω ζ → a ∈ acs η → a ∈ acs ζ := by
      intro η ζ p q m
      have t := tm p.can' m
      have := (p.symm.act a t.1.le t.2).1 m
      have t' := turn_mem (other c) ⟨t.1.le,t.2⟩
      have := (q.act _ t'.1 t'.2).1 this
      have e := tk_back (-w) (other c) (a:=a) ⟨t.1.le,t.2⟩
      simp only [neg_neg,other_other] at e
      rwa [e] at this
    exact ⟨key h h',key h' h⟩
theorem Rot.eq (h : Rot w c ω ω') : ω' = rot w c ω := h.uniq (rot_rot h.can ⟨h.clo,h.no⟩)
theorem Rot.reg (h : Rot w c ω ω') : Reg c ω := ⟨h.clo,h.no⟩
theorem rot_back (can : Can J ω) (r : Reg c ω) : rot (-w) (other c) (rot w c ω) = ω :=
  (rot_rot can r).symm.eq.symm
end FH.TT
#print axioms FH.TT.rot_rot
#print axioms FH.TT.Rot.vm
#print axioms FH.TT.rot_back

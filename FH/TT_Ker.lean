/-
TT: the one-cube kernel under the translation, for a cube in any position, across both seams.
Every glued history is carried to a glued history; labels, word at the seam and order of the free
times are changed accordingly.
-/
import FH.TT_Mark
import FH.CT_GlueEmb
import FH.CN_Iso
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FH.CT.Tile (unique unB_nodup)
variable {d J : ℕ} [NeZero d] [NeZero J]

open Classical in
/-- the labels of n free events, without conditions -/
abbrev Lb (d n : ℕ) [NeZero d] := (Pl d → Letter) × (Fin n → EvT d)
def okL (J : ℕ) [NeZero J] (Q : Box) {n : ℕ} (b : Lb d n) : Prop :=
  (∀ x, ¬ seam Q J x → b.1 x = .e) ∧ ∀ i, ∀ u ∈ uo (Sum.inl (b.2 i) : Ac d), inS Q u.1
def fl {n : ℕ} (b : Lb d n) (t : Fin n → ℝ) : List (ℝ × Ac d) := List.ofFn fun i => (t i,(Sum.inl (b.2 i) : Ac d))
open Classical in
def gl (Q : Box) (G : Finset (MkB d J)) (e : ExB d J) {n : ℕ} (b : Lb d n) (t : Fin n → ℝ) : Hs d :=
  mkH (fun x => if seam Q J x then b.1 x else e.2.2.1.1.2.1 x) (skt (acs e.2.2.1 ++ fl b t ++ unB G))
/-- free times in the interval -/
def inTs (J : ℕ) (Q : Box) {n : ℕ} (t : Fin n → ℝ) : Prop := ∀ i, inT Q J (t i)

theorem skt_congr {l l' : List (ℝ × Ac d)} (h : l.Perm l') : skt l = skt l' :=
  FH.PD.perm_eq (r:=fun a a' => key a ≤ key a') (fun _ _ p q => FH.PD.key_inj (le_antisymm p q))
    (((skt_pm l).trans h).trans (skt_pm l').symm) (FH.PD.skt_pw l) (FH.PD.skt_pw l')

/-- the data on both sides -/
structure Ctx (w : Site) (c : Fin (J+1)) (Q Q' : Box) (ω ω' : Hs d) (G G' G₁ G₁' : Finset (MkB d J)) : Prop where
  r : Rot w c ω ω'
  s : Sh d w c Q Q'
  m : MR w c G G'
  hG : ∀ z ∈ G, 0 < dep Q z.cell
  hG' : ∀ z ∈ G', 0 < dep Q' z.cell
  hl : Q.len < J

variable {w : Site} {c : Fin (J+1)} {Q Q' : Box} {ω ω' : Hs d} {G G' G₁ G₁' : Finset (MkB d J)}

theorem Ctx.symm (h : Ctx w c Q Q' ω ω' G G' G₁ G₁') : Ctx (-w) (other c) Q' Q ω' ω G' G G₁' G₁ :=
  ⟨h.r.symm,h.s.symm,h.m.symm,h.hG',h.hG,by rw [h.s.sizes.2.2]; exact h.hl⟩

theorem acts_perm (r : Rot w c ω ω') : (acs ω').Perm ((acs ω).map (tk w c)) := by
  refine (List.perm_ext_iff_of_nodup (unique r.can') (tk_map_nodup (fun _ m => tm r.can m) (unique r.can))).2 fun a => ?_
  rw [List.mem_map]
  constructor
  · intro m
    have t := tm r.can' m
    exact ⟨_,(r.symm.act a t.1.le t.2).1 m,tk_back' t⟩
  · rintro ⟨b,m,rfl⟩
    have t := tm r.can m
    exact (r.act b t.1.le t.2).1 m

theorem outer_perm (r : Rot w c ω ω') (s : Sh d w c Q Q') :
    (acs (extC Q' ω' G₁').2.2.1).Perm ((acs (extC Q ω G₁).2.2.1).map (tk w c)) := by
  classical
  have e : ∀ (Q : Box) (ω : Hs d) (G : Finset (MkB d J)), acs (extC Q ω G).2.2.1 = (acs ω).filter fun a => decide (¬ inA Q J a) := by
    intro Q ω G; unfold extC; dsimp only; rw [acs_mkH']
  rw [e,e]
  refine ((acts_perm r).filter _).trans (List.Perm.of_eq ?_)
  rw [List.filter_map]
  refine congrArg _ (List.filter_congr fun a _ => ?_)
  exact decide_eq_decide.2 (not_congr (s.act a))

variable {n : ℕ} {j : Fin (n+1)} {t : Fin n → ℝ} {b : Lb d n}

open Classical in
/-- the translated label; the word at the new seam is read from the glued history -/
def Tb (w : Site) (c : Fin (J+1)) (j : Fin (n+1)) (Q Q' : Box) (G : Finset (MkB d J)) (e : ExB d J)
    (t : Fin n → ℝ) (b : Lb d n) : Lb d n :=
  (fun y => if seam Q' J y then (rot w c (gl Q G e b t)).1.2.1 y else .e, fun i => ev w (b.2 ((advance j).symm i)))

theorem mem_gl {e : ExB d J} {a} : a ∈ acs (gl Q G e b t) ↔ a ∈ acs e.2.2.1 ∨ a ∈ fl b t ∨ a ∈ unB G := by
  unfold gl
  rw [acs_mkH',(skt_pm _).mem_iff,List.mem_append,List.mem_append,or_assoc]

theorem free_perm (hs : Slice c j t) (α : Pl d → Letter) :
    (fl ((α,fun i => ev w (b.2 ((advance j).symm i))) : Lb d n) (spin c j t)).Perm ((fl b t).map (tk w c)) := by
  unfold fl
  rw [List.map_ofFn]
  have e : (tk w c ∘ fun i => (t i,(Sum.inl (b.2 i) : Ac d))) =
      (fun i => (spin c j t i,(Sum.inl (ev w (b.2 ((advance j).symm i))) : Ac d))) ∘ (advance j) := by
    funext i
    simp only [Function.comp_apply,Equiv.symm_apply_apply,hs.clock]
    rfl
  rw [e]
  exact (Equiv.Perm.ofFn_comp_perm (advance j) _).symm

section step
variable (h : Ctx w c Q Q' ω ω' G G' G₁ G₁') (hs : Slice c j t) (ok : okL J Q b) (ht : inTs J Q t)
  (can : Can J (gl Q G (extC Q ω G₁) b t))
  (kin : Kin Q J (extC Q ω G₁).1 (extC Q ω G₁).2.1 (gl Q G (extC Q ω G₁) b t))
include h hs ok ht can kin

theorem same_out : SameE Q J ω (gl Q G (extC Q ω G₁) b t) := by
  classical
  refine ⟨fun a ha => ?_,fun x hx => ?_,fun x hx => ?_⟩
  · rw [mem_gl,ext_acs rfl]
    refine ⟨fun m => .inl ⟨m,ha⟩,?_⟩
    rintro (m|m|m)
    · exact m.1
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.1 m
      exact absurd ⟨ht i,ok.2 i⟩ ha
    · obtain ⟨z,h1,h2⟩ := mem_unB.1 m
      exact absurd (mark_in h2 (h.hG z h1) fun x t h0 h1 h => dep_in Q x t h0 h1 h) ha
  · change _ = if seam Q J x then _ else if seam Q J x then _ else _
    rw [if_neg hx,if_neg hx]
  · rw [(kin.2.1 x hx).2]
    exact (if_pos hx).symm

theorem reg_gl : Reg c (gl Q G (extC Q ω G₁) b t) := by
  classical
  have S := same_out h hs ok ht can kin
  constructor
  · intro x
    by_cases q : seam Q J x
    · exact kin.2.2 x q
    · have E : Exp Q J x J := by
        by_cases hS : inS Q x
        · refine .inr ?_; rw [if_neg fun p => q ⟨hS,p⟩]; exact .inr (mdR_pos _).2
        · exact .inl hS
      rw [← (ext_vl h.hl h.r.can can S (Nat.cast_nonneg J) E).1,h.r.clo x,S.wd x q]
  · intro a m
    rcases mem_gl.1 m with m|m|m
    · exact h.r.no a ((ext_acs rfl).1 m).1
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.1 m
      exact (hs.good.2 i).neq _
    · exact h.m.no a m

/-- words off the new seam -/
theorem word_out {y : Pl d} (hy : ¬ seam Q' J y) :
    ω'.1.2.1 y = (rot w c (gl Q G (extC Q ω G₁) b t)).1.2.1 y := by
  have R := rot_rot (w:=w) can (reg_gl h hs ok ht can kin)
  have S := same_out h hs ok ht can kin
  obtain ⟨x,rfl⟩ := (mv w).surjective y
  rw [h.r.word,R.word]
  have k : ∀ s : ℝ, turn c s = 0 → ¬ (inS Q x ∧ inT Q J s) := by
    rintro s e ⟨p,q⟩
    refine hy ⟨(h.s.base x).2 p,?_⟩
    rw [← e]; exact (h.s.time s).2 q
  rcases (c0 c).eq_or_lt with e|e
  · rw [← e,vl0 h.r.can,vl0 can]
    refine S.wd x (k 0 ?_)
    rw [turn,if_neg (by rw [← e]; exact lt_irrefl _),← e,sub_zero]
  · rcases (cle c).lt_or_eq with f|f
    · refine (ext_vl h.hl h.r.can can S e.le ((Exp_iff Q h.hl x e f).1 (k _ ?_))).1
      rw [turn,if_neg (lt_irrefl _),sub_self]
    · rw [f,h.r.clo,R.clo]
      refine S.wd x (k 0 ?_)
      have := split_time c
      rw [turn,if_pos e]; linarith

theorem glue_eq : gl Q' G' (extC Q' ω' G₁') (Tb w c j Q Q' G (extC Q ω G₁) t b) (spin c j t) =
    rot w c (gl Q G (extC Q ω G₁) b t) := by
  classical
  have P : (acs (extC Q' ω' G₁').2.2.1 ++ fl (Tb w c j Q Q' G (extC Q ω G₁) t b) (spin c j t) ++ unB G').Perm
      ((acs (gl Q G (extC Q ω G₁) b t)).map (tk w c)) := by
    have a : (acs (gl Q G (extC Q ω G₁) b t)).Perm (acs (extC Q ω G₁).2.2.1 ++ fl b t ++ unB G) := by
      unfold gl; rw [acs_mkH']; exact skt_pm _
    refine List.Perm.trans ?_ (a.map _).symm
    rw [List.map_append,List.map_append]
    exact ((outer_perm h.r h.s).append (free_perm hs _)).append h.m.perm
  have W : (fun y => if seam Q' J y then (Tb w c j Q Q' G (extC Q ω G₁) t b).1 y else (extC Q' ω' G₁').2.2.1.1.2.1 y) =
      (rot w c (gl Q G (extC Q ω G₁) b t)).1.2.1 := by
    funext y
    by_cases q : seam Q' J y
    · rw [if_pos q]; exact if_pos q
    · rw [if_neg q,← word_out h hs ok ht can kin q]; exact if_neg q
  unfold gl at P W ⊢
  rw [W,skt_congr P]; rfl

theorem kin_rot : Kin Q' J (extC Q' ω' G₁').1 (extC Q' ω' G₁').2.1 (rot w c (gl Q G (extC Q ω G₁) b t)) := by
  classical
  have g := reg_gl h hs ok ht can kin
  have R := rot_rot (w:=w) can g
  refine ⟨fun i y p hp hy => ?_,fun y hy => ?_,fun y _ => R.clo' y⟩
  · obtain ⟨x,rfl⟩ := (mv w).surjective y
    obtain ⟨a,ha,e⟩ := mem_rot.1 (mem_acs'.2 ⟨i,rfl⟩)
    have e₁ : turn c a.1 = _ := congrArg Prod.fst e
    have e₂ : ac w a.2 = _ := congrArg Prod.snd e
    have ta := tm can ha
    obtain ⟨k,rfl⟩ := mem_acs'.1 ha
    dsimp only at e₁ e₂
    rw [← e₂,tu_ac] at hp
    rw [← e₁] at hy ⊢
    have q := kin.1 k x p hp ⟨(h.s.base x).1 hy.1,(h.s.time _).1 hy.2⟩
    rw [← q,← R.vm x ta.1 ta.2.le]
    congr 1
    unfold turn turnR
    have ne := g.2 _ ha
    dsimp only at ne
    by_cases l : (gl Q G (extC Q ω G₁) b t).2 k < c.val
    · rw [if_pos l,if_pos l.le]
    · rw [if_neg l,if_neg (not_le.2 (lt_of_le_of_ne (not_lt.1 l) (Ne.symm ne)))]
  · obtain ⟨x,rfl⟩ := (mv w).surjective y
    have hx := (h.s.base x).1 hy
    obtain ⟨p,q⟩ := kin.2.1 x hx
    have t0 := md_pos (J:=J) Q.t0
    have t1 := mdR_pos (J:=J) Q.t1
    constructor
    · refine Eq.trans ?_ (if_pos hy).symm
      rw [h.s.start,R.vl x _ t0.1 t0.2,h.r.vl x _ t0.1 t0.2,p]; exact if_pos hx
    · refine Eq.trans ?_ (if_pos hy).symm
      rw [h.s.stop,R.vm x t1.1 t1.2,h.r.vm x t1.1 t1.2,q]; exact if_pos hx

theorem ok_T : okL J Q' (Tb w c j Q Q' G (extC Q ω G₁) t b) := by
  refine ⟨fun y hy => if_neg hy,fun i => ?_⟩
  have := ok.2 ((advance j).symm i)
  intro u hu
  exact (all_uo (w:=w) (a:=Sum.inl (b.2 ((advance j).symm i))) (p:=fun u => inS Q' u.1)).2
    (fun u hu => (h.s.base u.1).2 (this u hu)) u hu
theorem times_T : inTs J Q' (spin c j t) := by
  intro i
  obtain ⟨i,rfl⟩ := (advance j).surjective i
  rw [hs.clock]; exact (h.s.time _).2 (ht i)

theorem T_T : Tb (-w) (other c) (other j) Q' Q G' (extC Q' ω' G₁') (spin c j t)
    (Tb w c j Q Q' G (extC Q ω G₁) t b) = b := by
  classical
  have g := reg_gl h hs ok ht can kin
  refine Prod.ext (funext fun x => ?_) (funext fun i => ?_)
  · change (if seam Q J x then _ else _) = _
    by_cases q : seam Q J x
    · rw [if_pos q,glue_eq h hs ok ht can kin,rot_back can g]; exact if_pos q
    · rw [if_neg q]; exact (ok.1 x q).symm
  · change ev (-w) (ev w (b.2 ((advance j).symm ((advance (other j)).symm i)))) = _
    rw [ev_back,advance_other,Equiv.symm_symm,Equiv.symm_apply_apply]
end step
end FH.TT
#print axioms FH.TT.glue_eq
#print axioms FH.TT.kin_rot
#print axioms FH.TT.T_T

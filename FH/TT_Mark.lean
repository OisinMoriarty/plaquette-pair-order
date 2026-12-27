/-
TT: mark lists. Two lists correspond if their tokens (cell, kind, time, letters, source) do, and no
unit stands at the cut.
-/
import FH.TT_Box
import FH.CT_Install
import FH.CT_Markers
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FH.CT (Role Token role token See See.mono)
open FH.CT.Tile (site_cell act_inj unB_nodup)
variable {d J : ℕ} [NeZero d] [NeZero J] {w : Site} {c : Fin (J+1)} {G G' H H' : Finset (MkB d J)}

def turnRole (c : Fin (J+1)) : Role → Role
  | .un t l r s => .un (turn c t) l r s
  | .ps => .ps
  | .ed => .ed
def tok (w : Site) (c : Fin (J+1)) (p : Token d J) : Token d J := (rc w c p.1,turnRole c p.2)
def Sends (w : Site) (c : Fin (J+1)) (G G' : Finset (MkB d J)) : Prop := ∀ z ∈ G, See G' (tok w c (token z))

structure MR (w : Site) (c : Fin (J+1)) (G G' : Finset (MkB d J)) : Prop where
  send : Sends w c G G'
  back : Sends (-w) (other c) G' G
  no : ∀ a ∈ unB G, a.1 ≠ c.val
  no' : ∀ a ∈ unB G', a.1 ≠ (other c).val

theorem MR.symm (h : MR w c G G') : MR (-w) (other c) G' G :=
  ⟨h.back,by simpa only [neg_neg,other_other] using h.send,h.no',by simpa only [other_other] using h.no⟩
theorem MR.empty (w : Site) (c : Fin (J+1)) : MR (d:=d) w c ∅ ∅ := by
  constructor <;> simp [Sends,unB]
open Classical in
theorem MR.union (h : MR w c G G') (k : MR w c H H') : MR w c (G∪H) (G'∪H') := by
  have u : ∀ {A B : Finset (MkB d J)} {a}, a ∈ unB (A∪B) → a ∈ unB A ∨ a ∈ unB B := by
    intro A B a m
    obtain ⟨z,hz,e⟩ := mem_unB.1 m
    exact (Finset.mem_union.1 hz).imp (fun q => mem_unB.2 ⟨z,q,e⟩) (fun q => mem_unB.2 ⟨z,q,e⟩)
  refine ⟨fun z hz => ?_,fun z hz => ?_,fun a m => (u m).elim (h.no a) (k.no a),
    fun a m => (u m).elim (h.no' a) (k.no' a)⟩
  · rcases Finset.mem_union.1 hz with q|q
    · exact (h.send z q).mono Finset.subset_union_left
    · exact (k.send z q).mono Finset.subset_union_right
  · rcases Finset.mem_union.1 hz with q|q
    · exact (h.back z q).mono Finset.subset_union_left
    · exact (k.back z q).mono Finset.subset_union_right

theorem mark_act {z z' : MkB d J} (h : token z' = tok w c (token z)) : z'.act = z.act.map (tk w c) := by
  have a : z'.cell = rc w c z.cell := congrArg Prod.fst h
  have r : role z' = turnRole c (role z) := congrArg Prod.snd h
  cases z with
  | ps x j => cases z' <;> first | rfl | simp [role,turnRole] at r
  | ed c n b => cases z' <;> first | rfl | simp [role,turnRole] at r
  | un x u l m s =>
    cases z' with
    | ps x j => simp [role,turnRole] at r
    | ed c n b => simp [role,turnRole] at r
    | un x' u' l' m' s' =>
      have q : x' = mv w x := by
        have := congrArg (fun w : RC d J => w.1.1) a
        simp only [MkB.cell,site_cell] at this
        rw [this]
        change mv w (cellR (x,u.1) : RC d J).1.1 = _
        rw [site_cell]
      simp only [role,turnRole,Role.un.injEq] at r
      obtain ⟨r₁,rfl,rfl,rfl⟩ := r
      subst q
      simp only [MkB.act,Option.map_some,tk,ac,one,List.map_cons,List.map_nil]
      rw [r₁]
theorem MR.units (h : MR w c G G') {a} (g : a ∈ unB G) : tk w c a ∈ unB G' := by
  obtain ⟨z,m,q⟩ := mem_unB.1 g
  obtain ⟨z',m',r⟩ := h.send z m
  exact mem_unB.2 ⟨z',m',by rw [mark_act r,q]; rfl⟩
theorem unit_time {a} (g : a ∈ unB G) : 0 < a.1 ∧ a.1 < J := by
  obtain ⟨z,m,q⟩ := mem_unB.1 g
  cases z with
  | ps x j => cases q
  | ed c n b => cases q
  | un x u l m s => have := Option.some.inj q; subst this; exact u.2
theorem tk_map_nodup {l : List (ℝ × Ac d)} (ht : ∀ a ∈ l, 0 < a.1 ∧ a.1 < J) (n : l.Nodup) :
    (l.map (tk w c)).Nodup := by
  refine List.Nodup.map_on ?_ n
  intro a ha b hb e
  have ta := ht a ha; have tb := ht b hb
  have u := congrArg (tk (-w) (other c)) e
  rwa [tk_back w c ⟨ta.1.le,ta.2⟩,tk_back w c ⟨tb.1.le,tb.2⟩] at u
theorem tk_back' {a : ℝ × Ac d} (h : 0 < a.1 ∧ a.1 < J) : tk w c (tk (-w) (other c) a) = a := by
  have := tk_back (-w) (other c) (a:=a) ⟨h.1.le,h.2⟩
  simpa only [neg_neg,other_other] using this
theorem MR.perm (h : MR w c G G') : (unB G').Perm ((unB G).map (tk w c)) := by
  refine (List.perm_ext_iff_of_nodup (unB_nodup _) (tk_map_nodup (fun _ => unit_time) (unB_nodup _))).2 ?_
  intro a
  constructor
  · intro m
    exact List.mem_map.2 ⟨_,h.symm.units m,tk_back' (unit_time m)⟩
  · intro m
    obtain ⟨b,hb,rfl⟩ := List.mem_map.1 m
    exact h.units hb
theorem MR.has (h : MR w c G G') {X : Finset (RC d J)} (hz : ∃ z ∈ G, z.cell ∈ X) :
    ∃ z ∈ G', z.cell ∈ X.image (rc w c) := by
  obtain ⟨z,m,u⟩ := hz
  obtain ⟨y,hy,q⟩ := h.send z m
  exact ⟨y,hy,by rw [show y.cell = rc w c z.cell from congrArg Prod.fst q]; exact Finset.mem_image_of_mem _ u⟩
theorem rc_back (w : Site) (c : Fin (J+1)) (z : RC d J) : rc (-w) (other c) (rc w c z) = z := by
  rw [rc_apply,rc_apply,base_apply,base_apply]
  dsimp only
  rw [mv_mv,advance_other,Equiv.symm_apply_apply]
theorem img_rc (X : Finset (RC d J)) : (X.image (rc w c)).image (rc (-w) (other c)) = X := by
  rw [Finset.image_image]
  exact (Finset.image_congr (g:=id) fun z _ => rc_back w c z).trans Finset.image_id
theorem MR.has_iff (h : MR w c G G') {X : Finset (RC d J)} :
    (∃ z ∈ G, z.cell ∈ X) ↔ ∃ z ∈ G', z.cell ∈ X.image (rc w c) := by
  refine ⟨h.has,fun q => ?_⟩
  have := h.symm.has q
  rwa [img_rc] at this
theorem MR.deep {Q Q' : Box} (h : MR w c G G') (s : Sh d w c Q Q') (hG : ∀ z ∈ G, 0 < dep Q z.cell) :
    ∀ z ∈ G', 0 < dep Q' z.cell := by
  intro z hz
  obtain ⟨y,hy,e⟩ := h.back z hz
  have q := hG y hy
  rwa [show y.cell = rc (-w) (other c) z.cell from congrArg Prod.fst e,s.symm.depth] at q
theorem ed_iff {z y : MkB d J} (h : token y = tok w c (token z)) : y.isEd = z.isEd := by
  have r : role y = turnRole c (role z) := congrArg Prod.snd h
  cases z <;> cases y <;> first | rfl | (simp [role,turnRole] at r)
theorem MR.plain {Q Q' : Box} {ω ω' : Hs d} (h : MR w c G G') (s : Sh d w c Q Q')
    (u : plB Q (extC Q ω G)) : plB Q' (extC Q' ω' G') := by
  intro z hz ed k
  obtain ⟨m,n⟩ := Finset.mem_filter.1 hz
  obtain ⟨y,hy,r⟩ := h.back z m
  have cc : y.cell = rc (-w) (other c) z.cell := congrArg Prod.fst r
  refine u y (Finset.mem_filter.2 ⟨hy,?_⟩) ((ed_iff r).trans ed) ?_
  · rw [cc,s.symm.depth]; exact n
  · rw [cc,s.symm.mem]; exact k
end FH.TT
#print axioms FH.TT.MR.union
#print axioms FH.TT.MR.perm
#print axioms FH.TT.MR.plain

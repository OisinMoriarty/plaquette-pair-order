/-
TT: admission under the translation. The wall record is moved by the lift of the translation, for a
cube in any position on the torus.
-/
import FH.TT_Ker
import FH.CT_Wall
open MeasureTheory
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FH.CT (slide_admitted)
open FH.CT.Tile (portion wall_acts wall_half)
open FH.P84S (sideOf outsideAt oneSite oneUnit cutHalf)
open FH.RiskH.Translate (move tag)
variable {d J : ℕ} [NeZero d] [NeZero J] {w : Site} {c : Fin (J+1)} {ω ω' : Hs d} {Q : Box}
  {G₁ G₁' : Finset (MkB d J)} {m n l : ℤ}

/-- the lift of the site shift -/
def ls (d : ℕ) (w : Site) (m n : ℤ) : Site := (w.1+d*m,w.2+d*n)
def lt (c : Fin (J+1)) (l : ℤ) : ℤ := -(c.val:ℤ)+J*l
abbrev bx (d : ℕ) (w : Site) (c : Fin (J+1)) (m n l : ℤ) (Q : Box) : Box := SY.shiftBox (ls d w m n) (lt c l : ℤ) Q
theorem bx_sh : Sh d w c Q (bx d w c m n l Q) := ⟨m,n,l,rfl⟩

theorem tp_ls (z : Site) : tp d (z+ls d w m n) = mv w (tp d z) := by
  rw [mv_tp]
  exact Prod.ext (tj_congr ⟨m,by change z.1+(w.1+d*m) = z.1+w.1+d*m; ring⟩)
    (tj_congr ⟨n,by change z.2+(w.2+d*n) = z.2+w.2+d*n; ring⟩)
theorem mem_bx (z : Site) : z+ls d w m n ∈ (bx d w c m n l Q).sites ↔ z ∈ Q.sites := by
  simp only [bx,SY.shiftBox,Box.sites,Finset.mem_product,Finset.mem_Ico,Prod.fst_add,Prod.snd_add]
  omega

theorem out_bx (a : Ac d) (z : Site) :
    outsideAt (bx d w c m n l Q) (ac w a) (z+ls d w m n) ↔ outsideAt Q a z := by
  unfold outsideAt
  rw [mem_bx,uo_ac,tp_ls]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨_,p,q,k⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.1 p
    exact ⟨v,hv,(mv w).injective q,fun u => k ((bx_sh.base v.1).2 u)⟩
  · rintro ⟨v,hv,q,k⟩
    exact ⟨_,List.mem_map_of_mem hv,congrArg (mv w) q,fun u => k ((bx_sh.base v.1).1 u)⟩
theorem side_bx (a : Ac d) (z : Site) :
    sideOf (bx d w c m n l Q) (ac w a) (z+ls d w m n) = sideOf Q a z := by
  have k : ∀ f, P84S.step (z+ls d w m n) f = P84S.step z f + ls d w m n := by
    intro f; cases f <;> refine Prod.ext ?_ ?_ <;> simp only [P84S.step,Prod.fst_add,Prod.snd_add] <;> ring
  have q : (fun f => outsideAt (bx d w c m n l Q) (ac w a) (P84S.step (z+ls d w m n) f)) =
      fun f => outsideAt Q a (P84S.step z f) := funext fun f => propext (by rw [k]; exact out_bx a _)
  unfold sideOf
  dsimp only
  rw [q]
theorem half_bx (a : Site) (k : ℤ) (t : ℝ) (u : Pl d × Letter × Letter) (z : Site) (f : Face) :
    cutHalf (t+k) (one w u) (z+a) f = move a k (cutHalf t u z f) := by
  cases f <;> simp [cutHalf,move,tag,faceFoot,one]
theorem unit_bx (a : Ac d) (t : ℝ) (u : Pl d × Letter × Letter) :
    (oneUnit (bx d w c m n l Q) (ac w a) (t+(lt c l:ℤ)) (one w u)).Perm
      ((oneUnit Q a t u).map (move (ls d w m n) (lt c l))) := by
  have p : (bx d w c m n l Q).sites.toList.Perm (Q.sites.toList.map (·+ls d w m n)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).map (add_left_injective _))).2 fun z => ?_
    rw [Finset.mem_toList,List.mem_map]
    constructor
    · intro h
      have e : z - ls d w m n + ls d w m n = z := sub_add_cancel _ _
      exact ⟨_,Finset.mem_toList.2 ((mem_bx _).1 (by rw [e]; exact h)),e⟩
    · rintro ⟨y,hy,rfl⟩
      exact (mem_bx y).2 (Finset.mem_toList.1 hy)
  unfold oneUnit
  refine ((p.filter _).flatMap_right _).trans (List.Perm.of_eq ?_)
  rw [List.filter_map,List.flatMap_map,List.map_flatMap]
  have f : ((fun z => decide (tp d z = (one w u).1)) ∘ fun x => x+ls d w m n) = fun z => decide (tp d z = u.1) := by
    funext z
    simp only [Function.comp_apply,tp_ls,one]
    exact decide_eq_decide.2 (mv w).injective.eq_iff
  rw [f]
  refine List.flatMap_congr fun z _ => ?_
  unfold oneSite
  rw [side_bx,List.map_map]
  exact List.map_congr_left fun f _ => half_bx _ _ t u z f

theorem portion_bx (a : ℝ × Ac d) :
    (portion J (bx d w c m n l Q) (tk w c a)).Perm ((portion J Q a).map (move (ls d w m n) (lt c l))) := by
  have e : (bx d w c m n l Q).t0+(bx d w c m n l Q).len/2 = Q.t0+Q.len/2 - c.val + J*l := by
    change Q.t0 + ((lt c l:ℤ):ℝ) + Q.len/2 = _
    unfold lt; push_cast; ring
  unfold portion
  by_cases q : inT Q J a.1 ∧ isMk a.2 = false
  · rw [if_pos q,if_pos ⟨(bx_sh.time a.1).2 q.1,(mk_ac w a.2).trans q.2⟩,e]
    change ((uo (ac w a.2)).flatMap (oneUnit _ (ac w a.2) (_ + cdf J (turn c a.1 - _)))).Perm _
    rw [cdf_turn,uo_ac,List.flatMap_map,List.map_flatMap]
    refine List.Perm.flatMap_left _ fun u _ => ?_
    have t := unit_bx (w:=w) (c:=c) (m:=m) (n:=n) (l:=l) (Q:=Q) a.2 (Q.t0+Q.len/2+cdf J (a.1-(Q.t0+Q.len/2))) u
    have r : Q.t0+Q.len/2+cdf J (a.1-(Q.t0+Q.len/2)) + ((lt c l:ℤ):ℝ) =
        Q.t0+Q.len/2 - c.val + J*l + cdf J (a.1-(Q.t0+Q.len/2)) := by unfold lt; push_cast; ring
    rwa [r] at t
  · rw [if_neg q,if_neg fun k => q ⟨(bx_sh.time a.1).1 k.1,(mk_ac w a.2).symm.trans k.2⟩]
    exact List.Perm.refl _

theorem ext_words (r : Rot w c ω ω') (G₁ G₁' : Finset (MkB d J)) {Q' : Box} (s : Sh d w c Q Q') (x : Pl d) :
    (extC Q' ω' G₁').1 (mv w x) = (extC Q ω G₁).1 x ∧ (extC Q' ω' G₁').2.1 (mv w x) = (extC Q ω G₁).2.1 x := by
  classical
  have t0 := md_pos (J:=J) Q.t0
  have t1 := mdR_pos (J:=J) Q.t1
  unfold extC
  dsimp only
  by_cases h : inS Q x
  · have h' := (s.base x).2 h
    rw [if_pos h,if_pos h',if_pos h,if_pos h',s.start,s.stop,r.vl x _ t0.1 t0.2,r.vm x t1.1 t1.2]
    exact ⟨rfl,rfl⟩
  · have h' := mt (s.base x).1 h
    rw [if_neg h,if_neg h',if_neg h,if_neg h']
    exact ⟨rfl,rfl⟩

theorem admitted (r : Rot w c ω ω') (P : Params) (H : ℝ≥0∞) (G₁ G₁' : Finset (MkB d J)) {Q' : Box} (s : Sh d w c Q Q') :
    Admitted P H Q (rcB Q (extC Q ω G₁)) ↔ Admitted P H Q' (rcB Q' (extC Q' ω' G₁')) := by
  classical
  obtain ⟨m,n,l,rfl⟩ := s
  refine slide_admitted (Q:=Q) (ls d w m n) (lt c l) (fun z => ?_) (fun z => ?_) (wall_half _ _) ?_
  · have k := (ext_words r G₁ G₁' (bx_sh (m:=m) (n:=n) (l:=l) (Q:=Q)) (tp d z)).1
    unfold rcB recT
    dsimp only
    rw [tp_ls]
    exact if_congr (mem_bx (c:=c) (l:=l) z) k rfl
  · have k := (ext_words r G₁ G₁' (bx_sh (m:=m) (n:=n) (l:=l) (Q:=Q)) (tp d z)).2
    unfold rcB recT
    dsimp only
    rw [tp_ls]
    exact if_congr (mem_bx (c:=c) (l:=l) z) k rfl
  · rw [wall_acts,wall_acts]
    refine ((outer_perm (G₁:=G₁) (G₁':=G₁') r (bx_sh (m:=m) (n:=n) (l:=l) (Q:=Q))).flatMap_right _).trans ?_
    rw [List.flatMap_map,List.map_flatMap]
    exact List.Perm.flatMap_left _ fun a _ => portion_bx a

theorem admits (r : Rot w c ω ω') (P : Params) (g : ℝ) {Q' : Box} (s : Sh d w c Q Q') (m : MR w c G₁ G₁') :
    adC P g Q (extC Q ω G₁) ↔ adC P g Q' (extC Q' ω' G₁') := by
  have A := admitted r P (FHG.Hof g) G₁ G₁' s
  constructor
  · rintro ⟨_,a,b⟩; exact ⟨Rok_ext Q' ⟨ω',r.can'⟩ _,m.plain s a,A.1 b⟩
  · rintro ⟨_,a,b⟩; exact ⟨Rok_ext Q ⟨ω,r.can⟩ _,m.symm.plain s.symm a,A.2 b⟩
end FH.TT
#print axioms FH.TT.admitted
#print axioms FH.TT.admits

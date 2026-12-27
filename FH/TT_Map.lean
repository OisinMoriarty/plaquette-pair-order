/-
TT: the common translation of the torus by a site vector w and by the integer time -c (the clock is
cut at c, FH.CY.GT.turn). Sites, cells, neighbours and the board of FH.CY_HBoard. Seams are crossed.
-/
import FH.TT_HTrial
import FH.CT_Slide
import FH.CT_Cubes
import FH.CT_Seen
import FH.R6_Loc
import FH.P84S_Spatial
import FH.CN_IsoS
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR
variable {d J : ℕ} [NeZero d] [NeZero J]

theorem tj_congr {n : ℕ} [NeZero n] {i j : ℤ} (h : ∃ k : ℤ, i = j + n * k) : PA.tj n i = PA.tj n j := by
  obtain ⟨k,rfl⟩ := h
  apply Fin.ext
  change (((j + n*k) % n).toNat) = (j % n).toNat
  rw [Int.add_mul_emod_self_left]
theorem tj_add (n : ℕ) [NeZero n] (i j : ℤ) : PA.tj n ((PA.tj n i).val + j) = PA.tj n (i + j) :=
  P84S.Sign.tj_add i j
theorem tj_val' (n : ℕ) [NeZero n] (i : ℤ) : ∃ k : ℤ, ((PA.tj n i).val : ℤ) = i + n * k := by
  have h : (n:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨-(i/n),?_⟩
  change (((i % n).toNat : ℕ):ℤ) = _
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ h),Int.emod_def]; ring

/-- cyclic shift of one coordinate -/
def ix (n : ℕ) [NeZero n] (k : ℤ) : Fin n ≃ Fin n where
  toFun i := PA.tj n (i.val + k)
  invFun i := PA.tj n (i.val - k)
  left_inv i := by
    dsimp only; rw [sub_eq_add_neg,tj_add,add_neg_cancel_right,CT.tj_plain]
  right_inv i := by
    dsimp only; rw [sub_eq_add_neg,tj_add,neg_add_cancel_right,CT.tj_plain]

/-- translation of the sites -/
def mv (w : Site) : Pl d ≃ Pl d := Equiv.prodCongr (ix d w.1) (ix d w.2)
theorem mv_apply (w : Site) (x : Pl d) : mv w x = tp d ((x.1.val:ℤ)+w.1,(x.2.val:ℤ)+w.2) := rfl
theorem mv_tp (w x : Site) : mv w (tp d x) = tp d (x+w) :=
  Prod.ext (tj_add d x.1 w.1) (tj_add d x.2 w.2)
theorem mv_symm (w : Site) (x : Pl d) : (mv w).symm x = mv (-w) x := rfl

theorem adv_val (c : Fin (J+1)) (i : Fin J) : ∃ k : ℤ, ((advance c i).val:ℤ) = i.val - c.val + J*k := by
  have := partition_at c
  rw [advance_val]
  split
  · exact ⟨1,by push_cast; omega⟩
  · exact ⟨0,by omega⟩
theorem adv_tj (c : Fin (J+1)) (i : ℤ) : advance c (PA.tj J i) = PA.tj J (i - c.val) := by
  obtain ⟨k,h⟩ := adv_val c (PA.tj J i)
  obtain ⟨l,g⟩ := tj_val' J i
  rw [← CT.tj_plain (advance c (PA.tj J i))]
  exact tj_congr ⟨l+k,by rw [h,g]; ring⟩

/-- first site of a bond -/
abbrev bs (p : Bd (FHG.tor d)) : Pl d := bfs p
/-- the board of the translation -/
def board (w : Site) : Board d where
  site := (mv w : Pl d ≃ Pl d)
  bond :=
    { toFun := fun p => CT.link (d:=d) (mv w (bs p)) p.1.2
      invFun := fun p => CT.link (d:=d) ((mv w).symm (bs p)) p.1.2
      left_inv := fun p => (congrArg (fun x => CT.link (d:=d) x p.1.2)
        ((mv w).symm_apply_apply (bs p))).trans (CT.link_eq p)
      right_inv := fun p => (congrArg (fun x => CT.link (d:=d) x p.1.2)
        ((mv w).apply_symm_apply (bs p))).trans (CT.link_eq p) }
  axis _ := rfl
  src _ := rfl
  dst p := by
    have key : ∀ (x : Pl d) (k : Bool), (bsn (CT.link (d:=d) (mv (d:=d) w x) k) : Pl d) = mv (d:=d) w (bsn (CT.link (d:=d) x k) : Pl d) := by
      intro x k
      cases k
      · rw [CT.step_false,CT.step_false,mv_tp]
        have h1 := tj_add d ((x.1.val:ℤ)+w.1) 0
        have h2 := tj_add d ((x.2.val:ℤ)+w.2) 1
        rw [add_zero,add_zero] at h1
        exact Prod.ext h1 (h2.trans (congrArg (PA.tj d) (by change _ = (x.2.val:ℤ)+1+w.2; ring)))
      · rw [CT.step_true,CT.step_true,mv_tp]
        have h1 := tj_add d ((x.1.val:ℤ)+w.1) 1
        have h2 := tj_add d ((x.2.val:ℤ)+w.2) 0
        rw [add_zero,add_zero] at h2
        exact Prod.ext (h1.trans (congrArg (PA.tj d) (by change _ = (x.1.val:ℤ)+1+w.1; ring))) h2
    exact key (bs p) p.1.2
@[simp] theorem board_site (w : Site) (x : Pl d) : (board w).site x = mv w x := rfl

/-- the translation of the unrefined cells -/
abbrev base (w : Site) (c : Fin (J+1)) : Pl d × Fin J ≃ Pl d × Fin J := (board w).nodes c
theorem base_apply (w : Site) (c : Fin (J+1)) (z : Pl d × Fin J) : base w c z = (mv w z.1,advance c z.2) := rfl
/-- the translation of the refined cells -/
def rc (w : Site) (c : Fin (J+1)) : RC d J ≃ RC d J := Equiv.prodCongr (base w c) (Equiv.refl _)
theorem rc_apply (w : Site) (c : Fin (J+1)) (z : RC d J) : rc w c z = (base w c z.1,z.2) := rfl

theorem nxt_base (w : Site) (c : Fin (J+1)) (z : Pl d × Fin J) (k : Fin 3) :
    nxt (base w c z) k = base w c (nxt z k) := by
  fin_cases k
  · change (tp d _,_) = (mv w (tp d _),_)
    rw [mv_tp]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · exact (tj_add d ((z.1.1.val:ℤ)+w.1) 1).trans (congrArg (PA.tj d) (by change _ = (z.1.1.val:ℤ)+1+w.1; ring))
    · have := tj_add d ((z.1.2.val:ℤ)+w.2) 0
      rw [add_zero,add_zero] at this; exact this
  · change (tp d _,_) = (mv w (tp d _),_)
    rw [mv_tp]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · have := tj_add d ((z.1.1.val:ℤ)+w.1) 0
      rw [add_zero,add_zero] at this; exact this
    · exact (tj_add d ((z.1.2.val:ℤ)+w.2) 1).trans (congrArg (PA.tj d) (by change _ = (z.1.2.val:ℤ)+1+w.2; ring))
  · change (mv w z.1,PA.tj J ((advance c z.2).val+1)) = (mv w z.1,advance c (PA.tj J (z.2.val+1)))
    rw [adv_tj]
    obtain ⟨k,h⟩ := adv_val c z.2
    exact Prod.ext rfl (tj_congr ⟨k,by rw [h]; ring⟩)

theorem floor_turn (c : Fin (J+1)) (t : ℝ) : ∃ k : ℤ, turn c t = t + ((-(c.val:ℤ) + J*k : ℤ):ℝ) := by
  have := split_time c
  unfold turn
  split
  · exact ⟨1,by push_cast; linarith⟩
  · exact ⟨0,by push_cast; ring⟩
theorem fract_turn (c : Fin (J+1)) (t : ℝ) : Int.fract (turn c t) = Int.fract t := by
  obtain ⟨k,h⟩ := floor_turn c t
  rw [h,Int.fract_add_intCast]
theorem tj_turn (c : Fin (J+1)) (t : ℝ) (m : ℤ) : PA.tj J (⌊turn c t⌋ + m) = advance c (PA.tj J (⌊t⌋ + m)) := by
  obtain ⟨k,h⟩ := floor_turn c t
  rw [h,Int.floor_add_intCast,adv_tj]
  exact tj_congr ⟨k,by ring⟩
/-- the refined cell of a translated point -/
theorem cellR_rot (w : Site) (c : Fin (J+1)) (x : Pl d) (t : ℝ) :
    (cellR (mv w x,turn c t) : RC d J) = rc w c (cellR (x,t)) := by
  unfold cellR
  dsimp only
  rw [fract_turn]
  split
  · exact Prod.ext (Prod.ext rfl (tj_turn c t (-1))) rfl
  · have := tj_turn c t 0
    rw [add_zero,add_zero] at this
    exact Prod.ext (Prod.ext rfl this) rfl

/-- translation of points, with a choice of periods -/
def sh3 (w : Site) (j : ℤ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ := (p.1+w.1,p.2.1+w.2,p.2.2+j)
theorem cdf_per {p : ℝ} (hp : p ≠ 0) (x : ℝ) (k : ℤ) : cdf p (x+p*k) = cdf p x := by
  unfold cdf
  rw [add_div,mul_div_cancel_left₀ _ hp,round_add_intCast]
  push_cast; ring
theorem pos_rc (w : Site) (c : Fin (J+1)) (z : RC d J) : ∃ m n l : ℤ,
    pos (rc w c z) = sh3 (w.1+d*m,w.2+d*n) (-(c.val:ℤ)+J*l) (pos z) := by
  obtain ⟨m,hm⟩ := tj_val' d ((z.1.1.1.val:ℤ)+w.1)
  obtain ⟨n,hn⟩ := tj_val' d ((z.1.1.2.val:ℤ)+w.2)
  obtain ⟨l,hl⟩ := adv_val c z.1.2
  have hm' : (((mv w z.1.1).1.val:ℕ):ℝ) = z.1.1.1.val+w.1+d*m := by exact_mod_cast hm
  have hn' : (((mv w z.1.1).2.val:ℕ):ℝ) = z.1.1.2.val+w.2+d*n := by exact_mod_cast hn
  have hl' : (((advance c z.1.2).val:ℕ):ℝ) = z.1.2.val-c.val+J*l := by exact_mod_cast hl
  refine ⟨m,n,l,?_⟩
  unfold pos sh3
  rw [rc_apply,base_apply]
  dsimp only
  rw [hm',hn',hl']
  push_cast
  exact Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) (by dsimp; ring))
/-- relative positions are unchanged -/
theorem cdf_rel (w : Site) (c : Fin (J+1)) (z : RC d J) (a : ℝ × ℝ × ℝ) (m n l : ℤ) :
    let b := sh3 (w.1+d*m,w.2+d*n) (-(c.val:ℤ)+J*l) a
    cdf d ((pos (rc w c z)).1-b.1) = cdf d ((pos z).1-a.1) ∧
    cdf d ((pos (rc w c z)).2.1-b.2.1) = cdf d ((pos z).2.1-a.2.1) ∧
    cdf J ((pos (rc w c z)).2.2-b.2.2) = cdf J ((pos z).2.2-a.2.2) := by
  obtain ⟨m',n',l',h⟩ := pos_rc w c z
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have hJ : (J:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne J
  dsimp only
  rw [h]
  unfold sh3
  dsimp only
  push_cast
  refine ⟨?_,?_,?_⟩
  · refine Eq.trans ?_ (cdf_per hd ((pos z).1-a.1) (m'-m)); congr 1; push_cast; ring
  · refine Eq.trans ?_ (cdf_per hd ((pos z).2.1-a.2.1) (n'-n)); congr 1; push_cast; ring
  · refine Eq.trans ?_ (cdf_per hJ ((pos z).2.2-a.2.2) (l'-l)); congr 1; push_cast; ring
/-- balls about corresponding centres -/
theorem ball_rc (w : Site) (c : Fin (J+1)) (a : ℝ × ℝ × ℝ) (m n l : ℤ) (ρ : ℝ) (z : RC d J) :
    rc w c z ∈ Bl (d:=d) (J:=J) (sh3 (w.1+d*m,w.2+d*n) (-(c.val:ℤ)+J*l) a) ρ ↔ z ∈ Bl a ρ := by
  obtain ⟨h1,h2,h3⟩ := cdf_rel w c z a m n l
  rw [CT.Tile.in_ball,CT.Tile.in_ball]
  unfold dP
  rw [h1,h2,h3]
end FH.TT
#print axioms FH.TT.board
#print axioms FH.TT.cellR_rot
#print axioms FH.TT.ball_rc

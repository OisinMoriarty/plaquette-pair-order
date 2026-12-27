/-
TT: cubes under the translation. The cube is moved in the lift by (w,-c) plus any periods; base,
interval, cells, depth and interior actions are carried along, for every position on the circle.
-/
import FH.TT_Rot
import FH.CT_InWeight
open MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.TT
open FH.PA FH.PB FH.HI FH.P FH.CY.GT FH.AR FH.R6
open FH.CT.Tile (core mem_core prod_core unique)
variable {d J : ℕ} [NeZero d] [NeZero J] {w : Site} {c : Fin (J+1)} {ω ω' : Hs d} {x : Pl d} {t : ℝ}
  {Q Q' : Box}

/-- Q' is a lift of the translate of Q -/
def Sh (d : ℕ) (w : Site) (c : Fin (J+1)) (Q Q' : Box) : Prop :=
  ∃ m n l : ℤ, Q' = SY.shiftBox (w.1+d*m,w.2+d*n) (-(c.val:ℤ)+J*l : ℤ) Q

theorem dne : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d

theorem Sh.symm (h : Sh d w c Q Q') : Sh d (-w) (other c) Q' Q := by
  obtain ⟨m,n,l,rfl⟩ := h
  have e : (c.val:ℤ)+(other c).val = J := by exact_mod_cast partition_at c
  refine ⟨-m,-n,-l+1,?_⟩
  have e₁ : (-w).1 + d * -m = -(w.1+d*m) := by change -w.1 + _ = _; ring
  have e₂ : (-w).2 + d * -n = -(w.2+d*n) := by change -w.2 + _ = _; ring
  have e₃ : (-((other c).val:ℤ)+J*(-l+1)) = -(-(c.val:ℤ)+J*l) := by linear_combination -e
  rw [e₁,e₂,e₃]
  unfold SY.shiftBox
  simp only [SY.offT_inv]
  cases Q
  simp only [Box.mk.injEq,true_and,and_true]
  refine ⟨by ring,by ring,by push_cast; ring⟩

theorem cdf_turn (c : Fin (J+1)) (t a : ℝ) (l : ℤ) : cdf J (turn c t - (a - c.val + J*l)) = cdf J (t - a) := by
  obtain ⟨k,e⟩ := floor_turn c t
  rw [e,← cdf_per (dne (d:=J)) (t-a) (k-l)]
  congr 1; push_cast; ring
theorem turnR_per (c : Fin (J+1)) (t : ℝ) : ∃ k : ℤ, turnR c t = t - c.val + J*k := by
  have := split_time c
  unfold turnR
  split_ifs
  · exact ⟨1,by push_cast; linarith⟩
  · exact ⟨0,by push_cast; ring⟩
theorem md_uniq {t r : ℝ} (h₀ : 0 ≤ r) (h₁ : r < J) {k : ℤ} (e : r = t + J*k) : md J t = r := by
  have p := Jpos (J:=J)
  have : Int.fract (t/J) = r/J := by
    rw [Int.fract_eq_iff]
    refine ⟨div_nonneg h₀ p.le,(div_lt_one p).2 h₁,-k,?_⟩
    rw [e]; push_cast; field_simp; ring
  rw [md,this,mul_div_cancel₀ _ p.ne']
theorem mdR_uniq {t r : ℝ} (h₀ : 0 < r) (h₁ : r ≤ J) {k : ℤ} (e : r = t + J*k) : mdR J t = r := by
  have p := Jpos (J:=J)
  have : Int.fract (-t/J) = 1 - r/J := by
    rw [Int.fract_eq_iff]
    refine ⟨sub_nonneg.2 ((div_le_one p).2 h₁),sub_lt_self _ (div_pos h₀ p),k-1,?_⟩
    rw [e]; push_cast; field_simp; ring
  rw [mdR,this]; field_simp; ring
theorem turnR_mem (c : Fin (J+1)) (h : 0 < t ∧ t ≤ J) : 0 < turnR c t ∧ turnR c t ≤ J := by
  have := split_time c
  have := Nat.cast_nonneg (α:=ℝ) (other c).val
  unfold turnR
  split_ifs with q
  · constructor <;> linarith [h.1]
  · push_neg at q; constructor <;> linarith [h.2,c0 c]

section
variable (h : Sh d w c Q Q')
include h

theorem Sh.sizes : Q'.L1 = Q.L1 ∧ Q'.L2 = Q.L2 ∧ Q'.len = Q.len := by
  obtain ⟨m,n,l,rfl⟩ := h; exact ⟨rfl,rfl,rfl⟩
theorem Sh.ends : ∃ l : ℤ, Q'.t0 = Q.t0 - c.val + J*l ∧ Q'.t1 = Q.t1 - c.val + J*l := by
  obtain ⟨m,n,l,rfl⟩ := h
  refine ⟨l,?_,?_⟩
  · change Q.t0 + _ = _; push_cast; ring
  · change (Q.t0 + _) + Q.len = (Q.t0+Q.len) - _ + _; push_cast; ring

theorem Sh.base (x : Pl d) : inS Q' (mv w x) ↔ inS Q x := by
  obtain ⟨m,n,l,rfl⟩ := h
  obtain ⟨m',hm⟩ := tj_val' d ((x.1.val:ℤ)+w.1)
  obtain ⟨n',hn⟩ := tj_val' d ((x.2.val:ℤ)+w.2)
  have hm' : (((mv w x).1.val:ℕ):ℝ) = x.1.val+w.1+d*m' := by exact_mod_cast hm
  have hn' : (((mv w x).2.val:ℕ):ℝ) = x.2.val+w.2+d*n' := by exact_mod_cast hn
  unfold inS SY.shiftBox
  dsimp only
  rw [hm',hn']
  have a := cdf_per (dne (d:=d)) (x.1.val - (Q.x1+((Q.L1:ℝ)-1)/2)) (m'-m)
  have b := cdf_per (dne (d:=d)) (x.2.val - (Q.x2+((Q.L2:ℝ)-1)/2)) (n'-n)
  rw [← a,← b]
  push_cast
  refine and_congr (iff_of_eq ?_) (iff_of_eq ?_) <;> congr 3 <;> ring

theorem Sh.mid : ∃ l : ℤ, Q'.t0+Q'.len/2 = (Q.t0+Q.len/2) - c.val + J*l := by
  obtain ⟨l,e,_⟩ := h.ends
  exact ⟨l,by rw [e,h.sizes.2.2]; ring⟩
theorem Sh.time (t : ℝ) : inT Q' J (turn c t) ↔ inT Q J t := by
  obtain ⟨l,e⟩ := h.mid
  unfold inT
  rw [e,cdf_turn,h.sizes.2.2]
theorem Sh.act (a : ℝ × Ac d) : inA Q' J (tk w c a) ↔ inA Q J a := by
  unfold inA
  refine and_congr (h.time _) ?_
  refine all_uo.trans (forall_congr' fun u => forall_congr' fun _ => h.base u.1)

theorem Sh.rel (z : RC d J) : rlc Q' d J (pos (rc w c z)) = rlc Q d J (pos z) := by
  obtain ⟨m,n,l,rfl⟩ := h
  obtain ⟨a,b,e⟩ := cdf_rel w c z (Q.x1+((Q.L1:ℝ)-1)/2,Q.x2+((Q.L2:ℝ)-1)/2,Q.t0+Q.len/2) m n l
  unfold rlc
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · refine Eq.trans ?_ a; congr 1; simp only [SY.shiftBox,sh3]; push_cast; ring
  · refine Eq.trans ?_ b; congr 1; simp only [SY.shiftBox,sh3]; push_cast; ring
  · refine Eq.trans ?_ e; congr 1; simp only [SY.shiftBox,sh3]; ring
theorem Sh.depth (z : RC d J) : dep Q' (rc w c z) = dep Q z := by
  unfold dep; rw [h.rel,h.sizes.1,h.sizes.2.1,h.sizes.2.2]
theorem Sh.mem (z : RC d J) : rc w c z ∈ cls' Q' ↔ z ∈ cls' Q := by
  unfold cls'
  rw [Finset.mem_filter,Finset.mem_filter,h.rel,h.sizes.1,h.sizes.2.1,h.sizes.2.2]
  simp only [Finset.mem_univ,true_and]
theorem Sh.cells : cls' (d:=d) (J:=J) Q' = (cls' Q).image (rc w c) := by
  ext y
  obtain ⟨z,rfl⟩ := (rc w c).surjective y
  rw [h.mem,Finset.mem_image]
  exact ⟨fun m => ⟨z,m,rfl⟩,fun ⟨u,m,e⟩ => (rc w c).injective e ▸ m⟩

theorem Sh.start : md J Q'.t0 = turn c (md J Q.t0) := by
  obtain ⟨l,e,_⟩ := h.ends
  obtain ⟨k,f⟩ := floor_turn c (md J Q.t0)
  obtain ⟨j,g⟩ := md_ex (J:=J) Q.t0
  have m := turn_mem c (md_pos (J:=J) Q.t0)
  refine md_uniq m.1 m.2 (k:=k+j-l) ?_
  rw [f,g,e]; push_cast; ring
theorem Sh.stop : mdR J Q'.t1 = turnR c (mdR J Q.t1) := by
  obtain ⟨l,_,e⟩ := h.ends
  obtain ⟨k,f⟩ := turnR_per c (mdR J Q.t1)
  obtain ⟨j,g⟩ := mdR_ex (J:=J) Q.t1
  have m := turnR_mem c (mdR_pos (J:=J) Q.t1)
  refine mdR_uniq m.1 m.2 (k:=k+j-l) ?_
  rw [f,g,e]; push_cast; ring

/-! ### interior weights -/
variable (r : Rot w c ω ω')
include r

theorem core_perm : (core J Q' ω').Perm ((core J Q ω).map (tk w c)) := by
  have nd : ((core J Q ω).map (tk w c)).Nodup := by
    refine List.Nodup.map_on ?_ ((unique r.can).filter _)
    intro a ha b hb e
    have ta := tm r.can (mem_core.1 ha).1; have tb := tm r.can (mem_core.1 hb).1
    have u := congrArg (tk (-w) (other c)) e
    rwa [tk_back w c ⟨ta.1.le,ta.2⟩,tk_back w c ⟨tb.1.le,tb.2⟩] at u
  refine (List.perm_ext_iff_of_nodup ((unique r.can').filter _) nd).2 fun a => ?_
  rw [List.mem_map]
  constructor
  · intro m
    obtain ⟨m,i⟩ := mem_core.1 m
    have t := tm r.can' m
    have e := tk_back (-w) (other c) (a:=a) ⟨t.1.le,t.2⟩
    simp only [neg_neg,other_other] at e
    exact ⟨_,mem_core.2 ⟨(r.symm.act a t.1.le t.2).1 m,(h.symm.act a).2 i⟩,e⟩
  · rintro ⟨b,m,rfl⟩
    obtain ⟨m,i⟩ := mem_core.1 m
    have t := tm r.can m
    exact mem_core.2 ⟨(r.act b t.1.le t.2).1 m,(h.act b).2 i⟩

open Classical in
theorem prod_same {M : Type} [CommMonoid M] (F : Ac d → M) (hF : ∀ a, F (ac w a) = F a) :
    (∏ i, if inA Q' J (ω'.2 i,ω'.1.2.2 i) then F (ω'.1.2.2 i) else 1) =
      ∏ i, if inA Q J (ω.2 i,ω.1.2.2 i) then F (ω.1.2.2 i) else 1 := by
  rw [prod_core,prod_core,((core_perm h r).map _).prod_eq,List.map_map]
  exact congrArg List.prod (List.map_congr_left fun a _ => hF a.2)

theorem occ_same : ocR J ω' (fun x t => inS Q' x ∧ inT Q' J t) = ocR J ω (fun x t => inS Q x ∧ inT Q J t) := by
  classical
  unfold ocR
  rw [← Equiv.sum_comp (mv w)]
  refine Finset.sum_congr rfl fun x _ => circle_integral c fun t ht => ?_
  rw [r.vl x t ht.1 ht.2]
  have q := and_congr (h.base x) (h.time t)
  by_cases k : inS Q x ∧ inT Q J t
  · rw [if_pos k,if_pos (q.2 k)]
  · rw [if_neg k,if_neg (mt q.1 k)]

theorem Din_same (P : Params) (g : ℝ) : Din P g Q' J ω' = Din P g Q J ω := by
  unfold Din
  rw [prod_same h r (am P g) (am_ac P g w),occ_same h r]
theorem wiT_same (P : Params) (hor : Bool) (y : C.Fld) : wiT Q' P hor J y ω' = wiT Q P hor J y ω := by
  have v : Q'.vol = Q.vol := by obtain ⟨m,n,l,rfl⟩ := h; rfl
  unfold wiT
  rw [prod_same h r (ta hor y) (ta_ac hor y w),occ_same h r,v]
end
end FH.TT
#print axioms FH.TT.Sh.symm
#print axioms FH.TT.Sh.cells
#print axioms FH.TT.Din_same
#print axioms FH.TT.wiT_same

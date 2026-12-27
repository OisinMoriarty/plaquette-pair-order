/-
The energy of a slab with markers against the open potential of the cube on a
fundamental domain: at most 19 d² apart when the slab has height d.
-/
import FH.P84L_Energy
noncomputable section
namespace FH.P84L
open FH FHG FH.HX.Cu FH.DT Classical
open FH.R4 hiding Srt
open FH.P84A
open P84T (Loose Soft)
variable {d J u : ℕ} {a b : ℤ} {δ ε : ℝ} {G : FHG.Graph} {T : List Timed} {p : Site}
  {X : Finset Cell} {Φ : FHG.MPot} {x : Site} {w : Word} {H : History} {Q : Box} {M M' : FHG.Marks}

theorem cell_in {s : ℤ} {t t' : ℝ} : cellTime s ⊆ Set.Icc t t' ↔ t ≤ s ∧ (s:ℝ)+1 ≤ t' := by
  constructor
  · intro h
    refine ⟨(h ⟨le_rfl,by linarith⟩).1,le_of_forall_lt fun c hc => ?_⟩
    have m : max (s:ℝ) ((c+(s+1))/2) ∈ cellTime s :=
      ⟨le_max_left _ _,max_lt (by linarith) (by linarith)⟩
    exact (show c < max (s:ℝ) ((c+(s+1))/2) from lt_max_of_lt_right (by linarith)).trans_le (h m).2
  · rintro ⟨x,y⟩ z hz
    exact ⟨x.trans hz.1,hz.2.le.trans y⟩

theorem Domain.inside (D : Domain d p a b δ Q) (δ0 : 0 < δ) (δ1 : δ < 1) :
    Q.inside X ↔ ∀ z ∈ X, z.1 ∈ bxS d p ∧ a+1 ≤ z.2 ∧ z.2 < b := by
  unfold Box.inside
  refine forall₂_congr fun z _ => and_congr (by rw [D.sites]) ?_
  rw [cell_in,D.low,D.high]
  exact offset_cells δ0 δ1 a b z.2

theorem share_moved (o : ℤ × ℤ) (X : Finset Cell) : P84A.share d (moved d o X) =
    ((X.filter fun z => ((z.1.1+o.1*d,z.1.2+o.2*d):Site) ∈ sites d).card:ℝ)/X.card := by
  have inj : Function.Injective fun z : Cell => ((z.1.1+o.1*(d:ℤ),z.1.2+o.2*(d:ℤ)),z.2+0) := by
    intro x y h
    simp only [Prod.mk.injEq,add_left_inj] at h
    exact Prod.ext (Prod.ext h.1.1 h.1.2) (by omega)
  unfold P84A.share moved shiftCells
  rw [Finset.filter_image,Finset.card_image_of_injective _ inj,Finset.card_image_of_injective _ inj]

theorem share_total (hd : 0 < d) (hX : X.Nonempty) (p1 : -(d:ℤ) < p.1 ∧ p.1 < d)
    (p2 : -(d:ℤ) < p.2 ∧ p.2 < d) (h : ∀ z ∈ X, z.1 ∈ bxS d p) :
    ∑ o ∈ turns, P84A.share d (moved d (-o.1,-o.2) X) = 1 := by
  have d0 : (0:ℤ) < d := by exact_mod_cast hd
  simp only [share_moved]
  rw [← Finset.sum_div,div_eq_one_iff_eq (by exact_mod_cast hX.card_pos.ne')]
  rw [← Nat.cast_sum]
  congr 1
  simp only [Finset.card_filter]
  rw [Finset.sum_comm,Finset.card_eq_sum_ones]
  refine Finset.sum_congr rfl fun z hz => ?_
  have k := h z hz
  rw [mem_bxS] at k
  have m1 := Int.emod_add_mul_ediv z.1.1 d
  have m2 := Int.emod_add_mul_ediv z.1.2 d
  have a0 := Int.emod_nonneg z.1.1 d0.ne'
  have b0 := Int.emod_nonneg z.1.2 d0.ne'
  have a1 := Int.emod_lt_of_pos z.1.1 d0
  have b1 := Int.emod_lt_of_pos z.1.2 d0
  have r {n : ℤ} (l : -(d:ℤ) < n) (r : n < 2*d) : -1 ≤ n/(d:ℤ) ∧ n/(d:ℤ) ≤ 1 :=
    ⟨(Int.le_ediv_iff_mul_le d0).mpr (by omega),
      Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul d0).mpr (by omega))⟩
  have q1 := r (n:=z.1.1) (by omega) (by omega)
  have q2 := r (n:=z.1.2) (by omega) (by omega)
  rw [Finset.sum_eq_single (z.1.1/(d:ℤ),z.1.2/(d:ℤ))]
  · refine if_pos (PA.mem_dom.mpr ?_)
    dsimp only
    constructor <;> constructor <;> nlinarith
  · intro o _ ne
    refine if_neg fun t => ne ?_
    have t := PA.mem_dom.mp t
    dsimp only at t
    refine Prod.ext ?_ ?_
    · exact (Int.ediv_eq_iff_of_pos d0).mpr ⟨by nlinarith,by nlinarith⟩ |>.symm
    · exact (Int.ediv_eq_iff_of_pos d0).mpr ⟨by nlinarith,by nlinarith⟩ |>.symm
  · intro n
    refine absurd ?_ n
    unfold turns
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    exact ⟨q1,q2⟩

def small (Φ : FHG.MPot) (d : ℕ) (Q : Box) (H : History) (M : FHG.Marks) (X : Finset Cell) : ℝ :=
  if Q.inside X ∧ 4*cdiam X < d then Φ X H M else 0
def large (Φ : FHG.MPot) (d : ℕ) (Q : Box) (H : History) (M : FHG.Marks) (X : Finset Cell) : ℝ :=
  if Q.inside X ∧ ¬ 4*cdiam X < d then Φ X H M else 0

def cells (d : ℕ) (p : Site) (a b : ℤ) : Finset Cell := bxS d p ×ˢ Finset.Ico (a+1) b

theorem cells_card (d : ℕ) (p : Site) (a : ℤ) (u : ℕ) : ((cells d p a (a+u)).card:ℝ) ≤ (d:ℝ)^2*u := by
  have h : (cells d p a (a+u)).card ≤ d*d*u := by
    unfold cells bxS
    rw [Finset.card_product,Finset.card_product,Int.card_Ico,Int.card_Ico,Int.card_Ico]
    refine Nat.mul_le_mul (Nat.mul_le_mul ?_ ?_) ?_ <;> omega
  calc ((cells d p a (a+u)).card:ℝ) ≤ (d*d*u:ℕ) := by exact_mod_cast h
    _ = _ := by push_cast; ring

attribute [local irreducible] rim

section
variable (hΦ : FHGR.U.PotOkM ε Φ) (D : Domain d p a b δ Q) (δ0 : 0 < δ) (δ1 : δ < 1)
include hΦ D δ0 δ1

theorem hit_inside (i : Q.inside X) (n : Φ X H M ≠ 0) : ∃ z ∈ cells d p a b, z ∈ X := by
  have ne : X.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro rfl
    exact n (hΦ.empty _ _)
  obtain ⟨z,hz⟩ := ne
  have k := (D.inside δ0 δ1).mp i z hz
  exact ⟨z,Finset.mem_product.mpr ⟨k.1,Finset.mem_Ico.mpr k.2⟩,hz⟩

theorem small_sum (H : History) (M : FHG.Marks) : Summable (small Φ d Q H M) := by
  obtain ⟨β,r⟩ := envelope hΦ.toPotOkM
  refine (r.charge (cells d p a b) zero_le_one fun X hX => ?_).1
  unfold small at hX ⊢
  split at hX
  next h =>
    obtain ⟨z,hz,k⟩ := hit_inside hΦ D δ0 δ1 h.1 hX
    exact ⟨z,hz,k,by rw [if_pos h,one_mul]; exact (r.major X _ _).trans (r.scale X)⟩
  next => exact absurd rfl hX

/-- supports of diameter at least d/4 are worth at most 1/d of a cell each -/
theorem large_sum (hd : 0 < d) (H : History) (M : FHG.Marks) : Summable (large Φ d Q H M) ∧
    |∑' X, large Φ d Q H M X| ≤ 1/(d:ℝ)*(cells d p a b).card := by
  obtain ⟨β,r⟩ := envelope hΦ.toPotOkM
  have d0 : (0:ℝ) < d := by exact_mod_cast hd
  refine r.charge (cells d p a b) (by positivity) fun X hX => ?_
  unfold large at hX ⊢
  split at hX
  next h =>
    obtain ⟨z,hz,k⟩ := hit_inside hΦ D δ0 δ1 h.1 hX
    refine ⟨z,hz,k,?_⟩
    rw [if_pos h,← mul_assoc]
    refine (r.major X _ _).trans (le_mul_of_one_le_left (r.nn X) ?_)
    have c : (d:ℝ) ≤ 4*cdiam X := by exact_mod_cast not_lt.mp h.2
    have c0 : (0:ℝ) ≤ cdiam X := Nat.cast_nonneg _
    have e : (d:ℝ) ≤ (1+(cdiam X:ℝ))^6 := by
      have b := one_add_mul_le_pow (show (-2:ℝ) ≤ cdiam X by linarith) 6
      push_cast at b
      linarith
    rw [one_div,inv_mul_eq_div,one_le_div d0]
    exact e
  next => exact absurd rfl hX

theorem open_split (hd : 0 < d) (H : History) (M : FHG.Marks) :
    FHG.PhiOnM Φ Q .open_ M H = (∑' X, small Φ d Q H M X) + ∑' X, large Φ d Q H M X := by
  rw [← (small_sum hΦ D δ0 δ1 H M).tsum_add (large_sum hΦ D δ0 δ1 hd H M).1]
  change (∑' X, if Q.inside X then Φ X H M else 0) = _
  refine tsum_congr fun X => ?_
  unfold small large
  by_cases i : Q.inside X <;> by_cases s : 4*cdiam X < d <;> simp [i,s]

theorem small_spread (hd : 0 < d) (H : History) (M : FHG.Marks) :
    (Summable fun X => P84A.share d X * ∑ o ∈ turns, small Φ d Q H M (moved d o X)) ∧
    ∑' X, P84A.share d X * ∑ o ∈ turns, small Φ d Q H M (moved d o X) =
      ∑' X, small Φ d Q H M X := by
  have sm := small_sum hΦ D δ0 δ1 H M
  let e (o : ℤ × ℤ) := FH.KG.shX ((-o.1)*(d:ℤ),(-o.2)*(d:ℤ)) 0
  have back (o : ℤ × ℤ) (Y : Finset Cell) : moved d o (e o Y) = Y := by
    have := moved_back (d:=d) (-o.1,-o.2) Y
    simpa only [neg_neg] using this
  have s1 (o : ℤ × ℤ) : Summable fun Y =>
      P84A.share d (moved d (-o.1,-o.2) Y) * small Φ d Q H M Y := by
    refine Summable.of_norm_bounded sm.abs fun Y => ?_
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (P84A.share_nn d _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (P84A.share_le d _)
  have eq (o : ℤ × ℤ) (Y : Finset Cell) :
      P84A.share d (e o Y) * small Φ d Q H M (moved d o (e o Y)) =
        P84A.share d (moved d (-o.1,-o.2) Y) * small Φ d Q H M Y := by rw [back]; rfl
  have s2 (o : ℤ × ℤ) : Summable fun X => P84A.share d X * small Φ d Q H M (moved d o X) := by
    rw [← (e o).summable_iff]
    exact (s1 o).congr fun Y => (eq o Y).symm
  simp only [Finset.mul_sum]
  refine ⟨summable_sum fun o _ => s2 o,?_⟩
  rw [Summable.tsum_finsetSum fun o _ => s2 o]
  have t (o : ℤ × ℤ) : ∑' X, P84A.share d X * small Φ d Q H M (moved d o X) =
      ∑' Y, P84A.share d (moved d (-o.1,-o.2) Y) * small Φ d Q H M Y := by
    rw [← (e o).tsum_eq]
    exact tsum_congr (eq o)
  rw [Finset.sum_congr rfl fun o _ => t o,← Summable.tsum_finsetSum fun o _ => s1 o]
  refine tsum_congr fun Y => ?_
  rw [← Finset.sum_mul]
  by_cases z : small Φ d Q H M Y = 0
  · rw [z,mul_zero]
  have i : Q.inside Y ∧ 4*cdiam Y < d := by by_contra n; exact z (if_neg n)
  unfold small at z
  rw [if_pos i] at z
  obtain ⟨y,_,hy⟩ := hit_inside hΦ D δ0 δ1 i.1 z
  rw [share_total hd ⟨y,hy⟩ D.p1 D.p2 fun v hv => ((D.inside δ0 δ1).mp i.1 v hv).1,one_mul]

omit hΦ in
theorem lost_hits (hd : 0 < d) (c : contained d (a+1) b X) (m : P84A.share d X ≠ 0)
    (conn : FH.B.Conn X) (i : ∀ o, ¬ Q.inside (moved d o X)) : ∃ z ∈ rim d p a b, z ∈ X := by
  by_contra n
  obtain ⟨y,hy⟩ := c.1
  have off : ∀ z ∈ X, ¬ (d:ℤ) ∣ z.1.1-p.1 ∧ ¬ (d:ℤ) ∣ z.1.2-p.2 := by
    intro z hz
    by_contra h
    rw [not_and_or,not_not,not_not] at h
    exact n (hits_rim hd hz (in_band m c.2.1 hz) (c.2.2 z hz) h)
  have one := one_copy hd conn hy off
  refine i (-(copyOf d p y.1).1,-(copyOf d p y.1).2) ((D.inside δ0 δ1).mpr fun v hv => ?_)
  obtain ⟨z,hz,e⟩ := mem_moved.mp hv
  have g := copy_in (p:=p) hd z.1
  rw [one z hz] at g
  rw [e]
  exact ⟨g,c.2.2 z hz⟩

/-- The energy of the slab with its markers against the potential of the open cube. -/
theorem lateral_energy (loose : Loose Φ) (even : Even d) (hd : 0 < d) (dJ : 0 < J)
    (B : Based d J G) (s : Shown d Q w T H) (lo : -2*(J:ℤ) ≤ a) (hi : b ≤ 3*(J:ℤ))
    (hM : ∀ X, Q.inside X → MarksSame X (liftM d J G.marks) M') :
    |energy (marked Φ fun _ => liftM d J G.marks) d (a+1) b ⟨w,T⟩ - FHG.PhiOnM Φ Q .open_ M' H| ≤
      (rim d p a b).card + 1/(d:ℝ)*(cells d p a b).card := by
  obtain ⟨β,r⟩ := envelope hΦ.toPotOkM
  have qt := quiet hΦ fun _ => liftM d J G.marks
  let Ψ := marked Φ fun _ => liftM d J G.marks
  have s1 := qt.summed d (a+1) b ⟨w,T⟩
  obtain ⟨s2,e2⟩ := small_spread hΦ D δ0 δ1 hd H M'
  obtain ⟨_,l⟩ := large_sum hΦ D δ0 δ1 hd H M'
  have d0 : (0:ℤ) < d := by exact_mod_cast hd
  have z := r.charge (f:=fun X => contribution Ψ d (a+1) b ⟨w,T⟩ X -
      P84A.share d X * ∑ o ∈ turns, small Φ d Q H M' (moved d o X)) (rim d p a b) zero_le_one (by
    intro X hX
    beta_reduce at hX ⊢
    have kill {o : ℤ × ℤ} (n : ¬ (contained d (a+1) b X ∧ Q.inside (moved d o X))) :
        small Φ d Q H M' (moved d o X) = 0 := by
      by_contra h
      have i : Q.inside (moved d o X) ∧ 4*cdiam (moved d o X) < d := by
        by_contra n; exact h (if_neg n)
      unfold small at h
      rw [if_pos i] at h
      obtain ⟨y,_,hy⟩ := hit_inside hΦ D δ0 δ1 i.1 h
      refine n ⟨(moved_contained o).mp ⟨⟨y,hy⟩,i.2,fun v hv => ?_⟩,i.1⟩
      exact ((D.inside δ0 δ1).mp i.1 v hv).2
    by_cases c : contained d (a+1) b X
    swap
    · exfalso
      apply hX
      rw [show contribution Ψ d (a+1) b ⟨w,T⟩ X = 0 from if_neg c,
        Finset.sum_eq_zero fun o _ => kill fun h => c h.1,mul_zero,sub_zero]
    have ce : contribution Ψ d (a+1) b ⟨w,T⟩ X =
        P84A.share d X * Φ X (localH d X ⟨w,T⟩) (liftM d J G.marks) := if_pos c
    by_cases m : P84A.share d X = 0
    · exact absurd (by rw [ce,m,zero_mul,zero_mul,sub_self]) hX
    by_cases i : ∃ o, Q.inside (moved d o X)
    · exfalso
      obtain ⟨o,i⟩ := i
      apply hX
      have place {o : ℤ × ℤ} (i : Q.inside (moved d o X)) {v : Cell} (hv : v ∈ X) :
          ((v.1.1+o.1*d,v.1.2+o.2*d):Site) ∈ bxS d p :=
        ((D.inside δ0 δ1).mp i _ (mem_moved.mpr ⟨v,hv,rfl⟩)).1
      rw [Finset.sum_eq_single o]
      · rw [ce,same_value hΦ loose even hd dJ B s D lo hi hM c m o i]
        unfold small
        rw [if_pos ⟨i,(show cdiam (moved d o X) = cdiam X from diam_sh _ _ _) ▸ c.2.1⟩,sub_self]
      · intro o' _ ne
        refine kill fun h => ne ?_
        obtain ⟨v,hv⟩ := c.1
        have k := bx_uniq hd (place h.2 hv) (place i hv) (by
          simp only [redT,Int.add_mul_emod_self_right])
        have k1 := congrArg Prod.fst k
        have k2 := congrArg Prod.snd k
        dsimp only at k1 k2
        exact Prod.ext (mul_right_cancel₀ d0.ne' (add_left_cancel k1))
          (mul_right_cancel₀ d0.ne' (add_left_cancel k2))
      · intro n
        refine absurd ?_ n
        obtain ⟨v,hv,hs⟩ := share_hit m
        have k := mem_bxS.mp (place i hv)
        have t := PA.mem_dom.mp hs
        have := D.p1; have := D.p2
        dsimp only at k
        unfold turns
        rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
        refine ⟨⟨?_,?_⟩,?_,?_⟩ <;> by_contra! <;> nlinarith
    push_neg at i
    rw [Finset.sum_eq_zero fun o _ => kill fun h => i o h.2,mul_zero,sub_zero] at hX ⊢
    have hv := (contribution_info hX).2.2
    have conn : FH.B.Conn X := by
      by_contra n
      exact hv (hΦ.conn X n _ _)
    have hit := lost_hits D δ0 δ1 hd c m conn i
    obtain ⟨z,hz,zX⟩ := hit
    refine ⟨z,hz,zX,?_⟩
    rw [one_mul]
    refine le_trans ?_ (r.scale X)
    rw [ce,abs_mul,abs_of_nonneg (P84A.share_nn d X)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (P84A.share_le d X)).trans (r.major X _ _))
  rw [s1.tsum_sub s2,e2] at z
  have t := z.2
  rw [one_mul] at t
  rw [open_split hΦ D δ0 δ1 hd]
  change |(∑' X, contribution Ψ d (a+1) b ⟨w,T⟩ X) - _| ≤ _
  rw [abs_le] at t l ⊢
  constructor <;> linarith [t.1,t.2,l.1,l.2]
end

#print axioms share_total
#print axioms large_sum
#print axioms small_spread
#print axioms lateral_energy
end FH.P84L

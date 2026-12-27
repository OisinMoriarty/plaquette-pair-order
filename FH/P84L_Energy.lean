/-
Lateral opening of one slab of the spatial torus, the energies: the potential of the
slab, read in any fundamental domain of the torus, differs from the potential of the
open cube on this domain by at most 19 d². The supports lost are those which meet the
rim of the domain and those of diameter at least d/4. Markers are arbitrary.
-/
import FH.P84A_MarkOpen
import FH.P84T_Period
noncomputable section
namespace FH.P84L
open FH FHG FH.HX.Cu FH.DT Classical
open FH.R4 hiding Srt
open FH.P84A
open P84T (Loose Soft)
variable {d J : ℕ} {a b : ℤ} {δ ε : ℝ} {G : FHG.Graph} {T : List Timed} {p : Site}
  {X : Finset Cell} {Φ : FHG.MPot} {x : Site} {w : Word} {H : History} {Q : Box} {M M' : FHG.Marks}

/-- the open cube on the fundamental domain with corner p, times a+δ to b+δ -/
structure Domain (d : ℕ) (p : Site) (a b : ℤ) (δ : ℝ) (Q : Box) : Prop where
  sites : Q.sites = bxS d p
  low : Q.t0 = offset a δ
  high : Q.t1 = offset b δ
  p1 : -(d:ℤ) < p.1 ∧ p.1 < d
  p2 : -(d:ℤ) < p.2 ∧ p.2 < d

/-- H shows on Q what the torus history shows at the reduced sites -/
structure Shown (d : ℕ) (Q : Box) (w : Word) (T : List Timed) (H : History) : Prop where
  before : Nice ⟨w,T⟩
  after : Nice H
  word : ∀ x ∈ Q.sites, H.w x = w (redT d x)
  list : ∀ x ∈ Q.sites, TV H.acts x = TV T (redT d x)

theorem Shown.at (s : Shown d Q w T H) (hx : x ∈ Q.sites) (t : ℝ) :
    wordAt H.w H.acts t x = wordAt w T t (redT d x) := by
  have p := nice_word s.after t x
  have q := nice_word s.before t (redT d x)
  rw [s.list x hx,s.word x hx] at p
  exact Option.some.inj (p.trans q.symm)

theorem Shown.count (s : Shown d Q w T H) (hd : 0 < d) (g : Q.sites = bxS d p) (t : ℝ) :
    count Q.sites (wordAt H.w H.acts t) = count (sites d) (wordAt w T t) := by
  unfold FH.count
  rw [g]
  refine Finset.sum_nbij' (redT d) (lf d p) (fun x _ => red_bx hd x) (fun x _ => lf_mem hd x)
    (fun x hx => (lf_eq hd hx).mpr (red_red x)) (fun x hx => (red_lf hd x).trans (bx_red hx))
    fun x hx => ?_
  rw [s.at (g ▸ hx)]

def moved (d : ℕ) (o : ℤ × ℤ) (X : Finset Cell) := shiftCells (o.1*d,o.2*d) 0 X

theorem mem_moved {o : ℤ × ℤ} {z : Cell} :
    z ∈ moved d o X ↔ ∃ y ∈ X, z = ((y.1.1+o.1*d,y.1.2+o.2*d),y.2) := by
  unfold moved shiftCells
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩; exact ⟨y,hy,by simp⟩
  · rintro ⟨y,hy,rfl⟩; exact ⟨y,hy,by simp⟩

theorem moved_contained (o : ℤ × ℤ) : contained d a b (moved d o X) ↔ contained d a b X := by
  unfold contained
  rw [show cdiam (moved d o X) = cdiam X from diam_sh _ _ _]
  refine and_congr ?_ (and_congr_right fun _ => ?_)
  · exact Finset.image_nonempty
  · constructor
    · intro h z hz
      exact h ((z.1.1+o.1*d,z.1.2+o.2*d),z.2) (mem_moved.mpr ⟨z,hz,rfl⟩)
    · intro h z hz
      obtain ⟨y,hy,e⟩ := mem_moved.mp hz
      rw [e]
      exact h y hy

theorem moved_back (o : ℤ × ℤ) (X : Finset Cell) : moved d (-o.1,-o.2) (moved d o X) = X := by
  ext z
  rw [mem_moved]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨v,hv,rfl⟩ := mem_moved.mp hy
    convert hv using 1
    refine Prod.ext (Prod.ext ?_ ?_) rfl <;> dsimp only <;> ring
  · intro hz
    refine ⟨_,mem_moved.mpr ⟨z,hz,rfl⟩,Prod.ext (Prod.ext ?_ ?_) rfl⟩ <;> dsimp only <;> ring

/-- a support and its copy in the cube have the same value -/
theorem same_value (hΦ : FHGR.U.PotOkM ε Φ) (loose : Loose Φ) (even : Even d) (hd : 0 < d)
    (dJ : 0 < J) (B : Based d J G) (s : Shown d Q w T H) (D : Domain d p a b δ Q)
    (lo : -2*(J:ℤ) ≤ a) (hi : b ≤ 3*(J:ℤ))
    (hM : ∀ X, Q.inside X → MarksSame X (liftM d J G.marks) M')
    (c : contained d (a+1) b X) (m : P84A.share d X ≠ 0) (o : ℤ × ℤ) (i : Q.inside (moved d o X)) :
    Φ X (localH d X ⟨w,T⟩) (liftM d J G.marks) = Φ (moved d o X) H M' := by
  have e : Even (d:ℤ) := by exact_mod_cast even
  have c' : contained d (a+1) b (moved d o X) := (moved_contained o).mpr c
  have x0 : Exposed d J X := fun z hz => by
    have k := in_band m c.2.1 hz
    simp only [band,Finset.mem_product,Finset.mem_Ico] at k
    have t := c.2.2 z hz
    unfold WindowC winS
    omega
  have x1 : Exposed d J (moved d o X) := fun z hz => by
    have k := (i z hz).1
    rw [D.sites,mem_bxS] at k
    have t := c'.2.2 z hz
    have := D.p1; have := D.p2
    unfold WindowC winS
    omega
  have n1 : Nice (localH d X ⟨w,T⟩) := nice_map _ s.before
  rw [← hΦ.periods (o.1*d,o.2*d) 0 X _ _ (e.mul_left _) (e.mul_left _)]
  refine loose.reads _ _ _ _ _ ?_ ?_
  · refine P84T.agree_cells (P84T.nice_shift n1 _ _) s.after ?_ ?_
    · intro z' hz t _
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hz
      have q := FH.PB.wordAt_shift (o.1*d,o.2*d) 0 (localH d X ⟨w,T⟩) t z.1
      rw [Int.cast_zero,add_zero] at q
      refine q.trans ((chart_word _ c.2.1 hz' t).trans ?_)
      refine Eq.trans ?_ (s.at (i _ hz).1 t).symm
      exact congrArg _ (red_space d (o.1,o.2,0) z.1).symm
    · intro z' hz v _
      obtain ⟨z,hz',rfl⟩ := Finset.mem_image.mp hz
      have q := P84T.entries_shift (localH d X ⟨w,T⟩) (o.1*d,o.2*d) 0 z.1
      have k : (TV (localH d X ⟨w,T⟩).acts z.1).map (P84T.later 0) =
          TV (localH d X ⟨w,T⟩).acts z.1 := by
        conv_rhs => rw [← List.map_id (TV (localH d X ⟨w,T⟩).acts z.1)]
        exact List.map_congr_left fun q _ => by simp [P84T.later]
      rw [k,chart_tv _ c.2.1 hz'] at q
      have r := s.list _ (i _ hz).1
      have y : redT d (z.1+(o.1*(d:ℤ),o.2*(d:ℤ))) = redT d z.1 := red_space d (o.1,o.2,0) z.1
      have r' : TV H.acts (z.1+(o.1*(d:ℤ),o.2*(d:ℤ))) = TV T (redT d z.1) := by
        rw [← y]; exact r
      change v ∈ TV _ (z.1+(o.1*(d:ℤ),o.2*(d:ℤ))) ↔ v ∈ TV _ (z.1+(o.1*(d:ℤ),o.2*(d:ℤ)))
      rw [q,r']
  · have k := B.same_period (o:=(o.1,o.2,0)) hd dJ x0
      (by simpa only [spaceT,clockT,zero_mul] using x1)
    simp only [spaceT,clockT,zero_mul] at k
    exact P84T.marks_trans k (hM _ i)

/-! ## The supports which are lost -/

def turns : Finset (ℤ × ℤ) := Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1

/-- a cell of a neighbouring copy of the cube that lies on the first line of the domain -/
def rim (d : ℕ) (p : Site) (a b : ℤ) : Finset Cell :=
  (((turns.image fun o => p.1 % d + o.1*d) ×ˢ Finset.Ico (-(d:ℤ)) (2*d)) ∪
    (Finset.Ico (-(d:ℤ)) (2*d) ×ˢ (turns.image fun o => p.2 % d + o.1*d))) ×ˢ Finset.Ico (a+1) b

theorem rim_card (d : ℕ) (p : Site) (a : ℤ) (u : ℕ) :
    ((rim d p a (a+u)).card:ℝ) ≤ 18*(d:ℝ)*u := by
  have three (q : ℤ) : (turns.image fun o => q % d + o.1*(d:ℤ)).card ≤ 3 := by
    have : (turns.image fun o => q % d + o.1*(d:ℤ)) ⊆
        (Finset.Icc (-1:ℤ) 1).image fun k => q % d + k*(d:ℤ) := by
      intro y hy
      obtain ⟨o,ho,rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨o.1,(Finset.mem_product.mp ho).1,rfl⟩
    exact (Finset.card_le_card this).trans (Finset.card_image_le.trans (by simp))
  have w : (Finset.Ico (-(d:ℤ)) (2*d)).card = 3*d := by rw [Int.card_Ico]; omega
  have t : (Finset.Ico (a+1) (a+(u:ℤ))).card ≤ u := by rw [Int.card_Ico]; omega
  have h : (rim d p a (a+u)).card ≤ (3*(3*d)+(3*d)*3)*u := by
    unfold rim
    rw [Finset.card_product]
    refine Nat.mul_le_mul ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) t
    · rw [Finset.card_product,w]; exact Nat.mul_le_mul_right _ (three _)
    · rw [Finset.card_product,w]; exact Nat.mul_le_mul_left _ (three _)
  calc ((rim d p a (a+u)).card:ℝ) ≤ ((3*(3*d)+(3*d)*3)*u:ℕ) := by exact_mod_cast h
    _ = _ := by push_cast; ring

/-- the number of the copy of the domain which holds a site -/
def copyOf (d : ℕ) (p x : Site) : ℤ × ℤ := ((x.1-p.1)/(d:ℤ),(x.2-p.2)/(d:ℤ))

theorem step_div {n m q : ℤ} (hd : 0 < q) (h : (n-m).natAbs ≤ 1) (n0 : ¬ q ∣ n) (m0 : ¬ q ∣ m) :
    n/q = m/q := by
  have a := Int.emod_add_mul_ediv n q
  have b := Int.emod_add_mul_ediv m q
  have a0 := Int.emod_nonneg n hd.ne'
  have b0 := Int.emod_nonneg m hd.ne'
  have a1 := Int.emod_lt_of_pos n hd
  have b1 := Int.emod_lt_of_pos m hd
  have a2 : n % q ≠ 0 := fun e => n0 (Int.dvd_of_emod_eq_zero e)
  have b2 : m % q ≠ 0 := fun e => m0 (Int.dvd_of_emod_eq_zero e)
  rcases lt_trichotomy (n/q) (m/q) with l|l|l
  · nlinarith [mul_le_mul_of_nonneg_left (show n/q+1 ≤ m/q by omega) hd.le,(show n-m ≥ -1 by omega),
      (show n % q ≤ q-1 by omega),(show 1 ≤ m % q by omega)]
  · exact l
  · nlinarith [mul_le_mul_of_nonneg_left (show m/q+1 ≤ n/q by omega) hd.le,(show n-m ≤ 1 by omega),
      (show m % q ≤ q-1 by omega),(show 1 ≤ n % q by omega)]

/-- a connected support which avoids the rim lies in one copy of the domain -/
theorem one_copy (hd : 0 < d) (conn : FH.B.Conn X) {y : Cell} (hy : y ∈ X)
    (off : ∀ z ∈ X, ¬ (d:ℤ) ∣ z.1.1-p.1 ∧ ¬ (d:ℤ) ∣ z.1.2-p.2) :
    ∀ z ∈ X, copyOf d p z.1 = copyOf d p y.1 := by
  have d0 : (0:ℤ) < d := by exact_mod_cast hd
  intro z hz
  have h := conn y hy z hz
  clear hz
  have key : z ∈ X ∧ copyOf d p z.1 = copyOf d p y.1 := by
    induction h with
    | refl => exact ⟨hy,rfl⟩
    | @tail u v _ s ih =>
      have k := s.2
      unfold cdist at k
      have a := off u ih.1
      have b := off v s.1
      refine ⟨s.1,Eq.trans (Prod.ext ?_ ?_) ih.2⟩
      · exact step_div d0 (by omega) b.1 a.1
      · exact step_div d0 (by omega) b.2 a.2
  exact key.2

theorem copy_in (hd : 0 < d) (x : Site) :
    ((x.1+(-(copyOf d p x).1)*(d:ℤ),x.2+(-(copyOf d p x).2)*(d:ℤ)):Site) ∈ bxS d p := by
  have d0 : (0:ℤ) < d := by exact_mod_cast hd
  have a := Int.emod_add_mul_ediv (x.1-p.1) d
  have b := Int.emod_add_mul_ediv (x.2-p.2) d
  have a0 := Int.emod_nonneg (x.1-p.1) d0.ne'
  have b0 := Int.emod_nonneg (x.2-p.2) d0.ne'
  have a1 := Int.emod_lt_of_pos (x.1-p.1) d0
  have b1 := Int.emod_lt_of_pos (x.2-p.2) d0
  rw [mem_bxS]
  unfold copyOf
  dsimp only
  constructor <;> constructor <;> nlinarith

theorem line_mem (hd : 0 < d) {n q : ℤ} (r : -(d:ℤ) ≤ n ∧ n < 2*d) (k : (d:ℤ) ∣ n-q) :
    n ∈ turns.image fun o => q % d + o.1*(d:ℤ) := by
  have d0 : (0:ℤ) < d := by exact_mod_cast hd
  have e : q % d = n % d := by
    obtain ⟨c,hc⟩ := k
    rw [show n = q+d*c by omega,Int.add_mul_emod_self_left]
  have lo : -1 ≤ n/(d:ℤ) := (Int.le_ediv_iff_mul_le d0).mpr (by omega)
  have hi : n/(d:ℤ) ≤ 1 := Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul d0).mpr (by omega))
  refine Finset.mem_image.mpr ⟨(n/(d:ℤ),0),?_,?_⟩
  · unfold turns
    rw [Finset.mem_product,Finset.mem_Icc,Finset.mem_Icc]
    exact ⟨⟨lo,hi⟩,by norm_num,by norm_num⟩
  · dsimp only
    rw [e]
    linarith [Int.emod_add_mul_ediv n d,mul_comm (d:ℤ) (n/d)]

theorem mem_rim {z : Cell} : z ∈ rim d p a b ↔
    ((z.1.1 ∈ (turns.image fun o => p.1 % d + o.1*(d:ℤ)) ∧ z.1.2 ∈ Finset.Ico (-(d:ℤ)) (2*d)) ∨
      z.1.1 ∈ Finset.Ico (-(d:ℤ)) (2*d) ∧ z.1.2 ∈ (turns.image fun o => p.2 % d + o.1*(d:ℤ))) ∧
      z.2 ∈ Finset.Ico (a+1) b := by
  unfold rim
  rw [Finset.mem_product,Finset.mem_union,Finset.mem_product,Finset.mem_product]

theorem hits_rim (hd : 0 < d) {z : Cell} (hz : z ∈ X) (B : z.1 ∈ band d)
    (t : a+1 ≤ z.2 ∧ z.2 < b) (h : (d:ℤ) ∣ z.1.1-p.1 ∨ (d:ℤ) ∣ z.1.2-p.2) :
    ∃ z ∈ rim d p a b, z ∈ X := by
  unfold band at B
  rw [Finset.mem_product] at B
  refine ⟨z,?_,hz⟩
  rw [mem_rim,Finset.mem_Ico (a:=a+1)]
  refine ⟨?_,t⟩
  rcases h with h|h
  · exact Or.inl ⟨line_mem hd (Finset.mem_Ico.mp B.1) h,B.2⟩
  · exact Or.inr ⟨B.1,line_mem hd (Finset.mem_Ico.mp B.2) h⟩

#print axioms Shown.count
#print axioms same_value
#print axioms rim_card
#print axioms one_copy
#print axioms hits_rim
end FH.P84L

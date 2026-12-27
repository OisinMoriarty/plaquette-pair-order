/-
Hull: supports of the torus potential against the ordinary supports that meet a cube (S2 of the lcb plan).
(a) meets_hull, support_lift  (b) proj_inj  (c) phi_zero.
The converse of (a) is false in general: the midpoint cell above the last time cell of the cube may
lie outside cls' and still put that time cell into the hull.
-/
import FH.TT_Data
import FH.CY_QBall
import FH.Clip_NP_General_Prior
import FH.Plus_Torus
open MeasureTheory FH.C FH.PA FH.PB
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.RiskH.NP.Hull
open FH.R6 FH.R6.CN FH.CY.GT Classical
variable {d J : ℕ} [NeZero d] [NeZero J]

/-! ### one coordinate -/
theorem site_in {n : ℕ} {L : ℕ} {x x1 : ℤ}
    (h : |cdf n ((x:ℝ) - (x1+((L:ℝ)-1)/2))| < L/2+1/2) : ∃ k : ℤ, x1 ≤ x+n*k ∧ x+n*k < x1+L := by
  unfold cdf at h
  set m := round (((x:ℝ) - (x1+((L:ℝ)-1)/2))/n)
  obtain ⟨a,b⟩ := abs_lt.1 h
  refine ⟨-m,?_,?_⟩
  · have : ((x1-1:ℤ):ℝ) < ((x+n*(-m):ℤ):ℝ) := by push_cast; linarith
    have := Int.cast_lt.1 this
    omega
  · have : ((x+n*(-m):ℤ):ℝ) < ((x1+L:ℤ):ℝ) := by push_cast; linarith
    exact Int.cast_lt.1 this
theorem site_mid {n : ℕ} {L : ℕ} (hL : 0 < L) {x x1 : ℤ}
    (h : |cdf n ((x:ℝ)+1/2 - (x1+((L:ℝ)-1)/2))| < L/2+1/2) : ∃ k : ℤ,
      (x1 ≤ x+n*k ∧ x+n*k < x1+L) ∨ (x1 ≤ x+1+n*k ∧ x+1+n*k < x1+L) := by
  unfold cdf at h
  set m := round (((x:ℝ)+1/2 - (x1+((L:ℝ)-1)/2))/n)
  obtain ⟨a,b⟩ := abs_lt.1 h
  refine ⟨-m,?_⟩
  have u : ((x1-2:ℤ):ℝ) < ((x+n*(-m):ℤ):ℝ) := by push_cast; linarith
  have v : ((x+n*(-m):ℤ):ℝ) < ((x1+L:ℤ):ℝ) := by push_cast; linarith
  have u := Int.cast_lt.1 u
  have v := Int.cast_lt.1 v
  omega
theorem time_in {n : ℕ} {x : ℤ} {t l : ℝ} (h : |cdf n ((x:ℝ)+1/2 - (t+l/2))| < l/2+1/2) :
    ∃ k : ℤ, t < ((x+n*k:ℤ):ℝ)+1 ∧ ((x+n*k:ℤ):ℝ) < t+l := by
  unfold cdf at h
  obtain ⟨a,b⟩ := abs_lt.1 h
  exact ⟨-round (((x:ℝ)+1/2 - (t+l/2))/n),by push_cast; linarith,by push_cast; linarith⟩
theorem time_mid {n : ℕ} {x : ℤ} {t l : ℝ} (hl : 0 < l) (h : |cdf n ((x:ℝ)+1/2+1/2 - (t+l/2))| < l/2+1/2) :
    ∃ k : ℤ, (t < ((x+n*k:ℤ):ℝ)+1 ∧ ((x+n*k:ℤ):ℝ) < t+l) ∨ (t < ((x+1+n*k:ℤ):ℝ)+1 ∧ ((x+1+n*k:ℤ):ℝ) < t+l) := by
  unfold cdf at h
  set m := round (((x:ℝ)+1/2+1/2 - (t+l/2))/n)
  obtain ⟨a,b⟩ := abs_lt.1 h
  refine ⟨-m,?_⟩
  push_cast
  rcases lt_or_ge t ((x:ℝ)+n*(-m)+1) with q|q
  · exact .inl ⟨q,by linarith⟩
  · exact .inr ⟨by linarith,by linarith⟩

theorem tj_rep {n : ℕ} [NeZero n] (x : Fin n) (e k : ℤ) : PA.tj n ((x:ℕ)+e+n*k) = PA.tj n ((x:ℕ)+e) :=
  TT.tj_congr ⟨k,by ring⟩
theorem tj_nat {n : ℕ} [NeZero n] (x : Fin n) (k : ℤ) : PA.tj n ((x:ℕ)+n*k) = x := by
  rw [TT.tj_congr ⟨k,rfl⟩]
  apply Fin.ext
  change (((x:ℕ):ℤ) % (n:ℤ)).toNat = x
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast x.2),Int.toNat_natCast]

/-- an ordinary cell meets the box -/
def Hit (Q : Box) (z : Cell) : Prop := z.1 ∈ Q.sites ∧ (cellTime z.2 ∩ Set.Ioo Q.t0 Q.t1).Nonempty
theorem hit_iff {Q : Box} {z : Cell} : Hit Q z ↔
    ((Q.x1 ≤ z.1.1 ∧ z.1.1 < Q.x1+Q.L1) ∧ Q.x2 ≤ z.1.2 ∧ z.1.2 < Q.x2+Q.L2) ∧ Q.t0 < z.2+1 ∧ (z.2:ℝ) < Q.t0+Q.len := by
  unfold Hit
  rw [show Q.sites = Finset.Ico Q.x1 (Q.x1+Q.L1) ×ˢ Finset.Ico Q.x2 (Q.x2+Q.L2) from rfl,Finset.mem_product,
    Finset.mem_Ico,Finset.mem_Ico]
  refine and_congr_right fun _ => ?_
  have hl := Q.hlen
  constructor
  · rintro ⟨t,⟨a,b⟩,c,e⟩
    unfold Box.t1 at e
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,b⟩
    refine ⟨(max (z.2:ℝ) Q.t0+min ((z.2:ℝ)+1) (Q.t0+Q.len))/2,⟨?_,?_⟩,?_,?_⟩ <;>
      (try unfold Box.t1) <;>
      rcases max_cases (z.2:ℝ) Q.t0 with ⟨e,_⟩|⟨e,_⟩ <;>
      rcases min_cases ((z.2:ℝ)+1) (Q.t0+Q.len) with ⟨f,_⟩|⟨f,_⟩ <;> rw [e,f] <;> linarith

omit [NeZero d] [NeZero J] in
theorem split_pos (Q : Box) (c : RC d J) (h : c ∈ cls' (d:=d) (J:=J) Q) :
    |cdf d ((pos c).1 - (Q.x1+((Q.L1:ℝ)-1)/2))| < Q.L1/2+1/2 ∧
    |cdf d ((pos c).2.1 - (Q.x2+((Q.L2:ℝ)-1)/2))| < Q.L2/2+1/2 ∧
    |cdf J ((pos c).2.2 - (Q.t0+Q.len/2))| < Q.len/2+1/2 := (Finset.mem_filter.1 h).2

/-- **(a)** a support that meets the refined cube has a cell of the cube in its hull -/
theorem meets_hull {Q : Box} (h1 : 0 < Q.L1) (h2 : 0 < Q.L2) {S : Finset (RC d J)}
    (h : ¬ Disjoint S (cls' (d:=d) (J:=J) Q)) : ∃ z : Cell, Hit Q z ∧ reduceCell d J z ∈ hul S := by
  obtain ⟨⟨⟨⟨x,y⟩,t⟩,o⟩,hs,hq⟩ := Finset.not_disjoint_iff.1 h
  obtain ⟨a,b,c⟩ := split_pos Q _ hq
  have own : ((x,y),t) ∈ hul S := FH.SY.hul_self hs
  have next : ∀ i, o = some i → nxt ((x,y),t) i ∈ hul S := fun i e => by
    subst e
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _,.inr ⟨i,.inr ⟨_,rfl,hs⟩⟩⟩
  have fin : ∀ u v w : ℤ, (Q.x1 ≤ u ∧ u < Q.x1+Q.L1) → (Q.x2 ≤ v ∧ v < Q.x2+Q.L2) →
      (Q.t0 < (w:ℝ)+1 ∧ (w:ℝ) < Q.t0+Q.len) → ((PA.tj d u,PA.tj d v),PA.tj J w) ∈ hul S →
      ∃ z : Cell, Hit Q z ∧ reduceCell d J z ∈ hul S :=
    fun u v w a b c r => ⟨((u,v),w),hit_iff.2 ⟨⟨a,b⟩,c⟩,r⟩
  clear hs hq h
  rcases o with _|i
  · rw [show (pos ((((x,y),t),none) : RC d J)).1 = (((x:ℕ):ℤ):ℝ) by simp [pos]] at a
    rw [show (pos ((((x,y),t),none) : RC d J)).2.1 = (((y:ℕ):ℤ):ℝ) by simp [pos]] at b
    rw [show (pos ((((x,y),t),none) : RC d J)).2.2 = (((t:ℕ):ℤ):ℝ)+1/2 by simp [pos]] at c
    obtain ⟨k,k1,k2⟩ := site_in a
    obtain ⟨l,l1,l2⟩ := site_in b
    obtain ⟨m,m1,m2⟩ := time_in c
    exact fin _ _ _ ⟨k1,k2⟩ ⟨l1,l2⟩ ⟨m1,m2⟩ (by rw [tj_nat,tj_nat,tj_nat]; exact own)
  · fin_cases i
    · have nx := next 0 rfl
      change |cdf d ((pos ((((x,y),t),some 0) : RC d J)).1 - _)| < _ at a
      change |cdf d ((pos ((((x,y),t),some 0) : RC d J)).2.1 - _)| < _ at b
      change |cdf J ((pos ((((x,y),t),some 0) : RC d J)).2.2 - _)| < _ at c
      rw [show (pos ((((x,y),t),some 0) : RC d J)).1 = (((x:ℕ):ℤ):ℝ)+1/2 by simp [pos]] at a
      rw [show (pos ((((x,y),t),some 0) : RC d J)).2.1 = (((y:ℕ):ℤ):ℝ) by simp [pos]] at b
      rw [show (pos ((((x,y),t),some 0) : RC d J)).2.2 = (((t:ℕ):ℤ):ℝ)+1/2 by simp [pos]] at c
      obtain ⟨k,kk⟩ := site_mid h1 a
      obtain ⟨l,l1,l2⟩ := site_in b
      obtain ⟨m,m1,m2⟩ := time_in c
      rcases kk with ⟨k1,k2⟩|⟨k1,k2⟩
      · exact fin _ _ _ ⟨k1,k2⟩ ⟨l1,l2⟩ ⟨m1,m2⟩ (by rw [tj_nat,tj_nat,tj_nat]; exact own)
      · refine fin _ _ _ ⟨k1,k2⟩ ⟨l1,l2⟩ ⟨m1,m2⟩ ?_
        rw [tj_rep,tj_nat,tj_nat]
        rw [FH.P84S.Motion.next_x] at nx; exact nx
    · have nx := next 1 rfl
      change |cdf d ((pos ((((x,y),t),some 1) : RC d J)).1 - _)| < _ at a
      change |cdf d ((pos ((((x,y),t),some 1) : RC d J)).2.1 - _)| < _ at b
      change |cdf J ((pos ((((x,y),t),some 1) : RC d J)).2.2 - _)| < _ at c
      rw [show (pos ((((x,y),t),some 1) : RC d J)).1 = (((x:ℕ):ℤ):ℝ) by simp [pos]] at a
      rw [show (pos ((((x,y),t),some 1) : RC d J)).2.1 = (((y:ℕ):ℤ):ℝ)+1/2 by simp [pos]] at b
      rw [show (pos ((((x,y),t),some 1) : RC d J)).2.2 = (((t:ℕ):ℤ):ℝ)+1/2 by simp [pos]] at c
      obtain ⟨k,k1,k2⟩ := site_in a
      obtain ⟨l,ll⟩ := site_mid h2 b
      obtain ⟨m,m1,m2⟩ := time_in c
      rcases ll with ⟨l1,l2⟩|⟨l1,l2⟩
      · exact fin _ _ _ ⟨k1,k2⟩ ⟨l1,l2⟩ ⟨m1,m2⟩ (by rw [tj_nat,tj_nat,tj_nat]; exact own)
      · refine fin _ _ _ ⟨k1,k2⟩ ⟨l1,l2⟩ ⟨m1,m2⟩ ?_
        rw [tj_nat,tj_rep,tj_nat]
        rw [FH.P84S.Motion.next_y] at nx; exact nx
    · have nx := next 2 rfl
      change |cdf d ((pos ((((x,y),t),some 2) : RC d J)).1 - _)| < _ at a
      change |cdf d ((pos ((((x,y),t),some 2) : RC d J)).2.1 - _)| < _ at b
      change |cdf J ((pos ((((x,y),t),some 2) : RC d J)).2.2 - _)| < _ at c
      rw [show (pos ((((x,y),t),some 2) : RC d J)).1 = (((x:ℕ):ℤ):ℝ) by simp [pos]] at a
      rw [show (pos ((((x,y),t),some 2) : RC d J)).2.1 = (((y:ℕ):ℤ):ℝ) by simp [pos]] at b
      rw [show (pos ((((x,y),t),some 2) : RC d J)).2.2 = (((t:ℕ):ℤ):ℝ)+1/2+1/2 by simp [pos]] at c
      obtain ⟨k,k1,k2⟩ := site_in a
      obtain ⟨l,l1,l2⟩ := site_in b
      obtain ⟨m,mm⟩ := time_mid Q.hlen c
      rcases mm with ⟨m1,m2⟩|⟨m1,m2⟩
      · exact fin _ _ _ ⟨k1,k2⟩ ⟨l1,l2⟩ ⟨m1,m2⟩ (by rw [tj_nat,tj_nat,tj_nat]; exact own)
      · refine fin _ _ _ ⟨k1,k2⟩ ⟨l1,l2⟩ ⟨m1,m2⟩ ?_
        rw [tj_nat,tj_nat,tj_rep]
        exact nx

/-! ### (b) -/
/-- **(b)** below the periods a support near the box is determined by its projection -/
theorem proj_inj {Q : Box} {r : ℝ} (l1 : (Q.L1:ℝ)+2*r ≤ d) (l2 : (Q.L2:ℝ)+2*r ≤ d) (l3 : Q.len+1+2*r ≤ J)
    {X Y : Finset Cell} (hX : Q.meets X) (hY : Q.meets Y) (cX : (cdiam X:ℝ) ≤ r) (cY : (cdiam Y:ℝ) ≤ r)
    (e : projection d J X = projection d J Y) : X = Y := by
  have near : ∀ {X : Finset Cell}, Q.meets X → (cdiam X:ℝ) ≤ r → ∀ z ∈ X,
      ((Q.x1:ℝ)-r ≤ z.1.1 ∧ (z.1.1:ℝ) ≤ Q.x1+Q.L1-1+r) ∧ ((Q.x2:ℝ)-r ≤ z.1.2 ∧ (z.1.2:ℝ) ≤ Q.x2+Q.L2-1+r) ∧
      (Q.t0-1-r < z.2 ∧ (z.2:ℝ) < Q.t0+Q.len+r) := by
    intro X h c z hz
    obtain ⟨u,hu,q⟩ := h
    obtain ⟨⟨⟨a1,a2⟩,b1,b2⟩,t1,t2⟩ := hit_iff.1 (show Hit Q u from q)
    obtain ⟨c1,c2,c3⟩ := FH.CN.crd hz hu
    have R : ∀ {a b : ℤ}, |a-b| ≤ (cdiam X:ℤ) → |(a:ℝ)-b| ≤ r := fun h => by
      refine le_trans ?_ c
      exact_mod_cast h
    obtain ⟨e1,e2⟩ := abs_le.1 (R c1)
    obtain ⟨f1,f2⟩ := abs_le.1 (R c2)
    obtain ⟨g1,g2⟩ := abs_le.1 (R c3)
    have a1 : (Q.x1:ℝ) ≤ u.1.1 := by exact_mod_cast a1
    have a2 : (u.1.1:ℝ)+1 ≤ Q.x1+Q.L1 := by exact_mod_cast a2
    have b1 : (Q.x2:ℝ) ≤ u.1.2 := by exact_mod_cast b1
    have b2 : (u.1.2:ℝ)+1 ≤ Q.x2+Q.L2 := by exact_mod_cast b2
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith
  have uniq : ∀ {n : ℕ} {a b : ℤ}, (n:ℤ) ∣ b-a → |(a:ℝ)-b| < n → a = b := by
    intro n a b h q
    have : |b-a| < n := by rw [abs_sub_comm]; exact_mod_cast q
    have := Int.eq_zero_of_abs_lt_dvd h this
    omega
  have sub : ∀ {X Y : Finset Cell}, Q.meets X → Q.meets Y → (cdiam X:ℝ) ≤ r → (cdiam Y:ℝ) ≤ r →
      projection d J X = projection d J Y → X ⊆ Y := by
    intro X Y hX hY cX cY e z hz
    have m : reduceCell d J z ∈ projection d J Y := e ▸ Finset.mem_image_of_mem _ hz
    obtain ⟨u,hu,q⟩ := Finset.mem_image.1 m
    obtain ⟨⟨q1,q2⟩,q3⟩ := cell_mod.1 q
    obtain ⟨⟨a1,a2⟩,⟨b1,b2⟩,t1,t2⟩ := near hX cX z hz
    obtain ⟨⟨a3,a4⟩,⟨b3,b4⟩,t3,t4⟩ := near hY cY u hu
    have : u = z := by
      refine Prod.ext (Prod.ext (uniq q1 ?_) (uniq q2 ?_)) (uniq q3 ?_) <;> rw [abs_lt] <;> constructor <;> linarith
    exact this ▸ hu
  exact (sub hX hY cX cY e).antisymm (sub hY hX cY cX e.symm)

/-! ### stages -/
variable {s : Data} {k : ℕ} {hor : Bool}

theorem radius_mono (hv : s.Valid) {i j : ℕ} (h : i ≤ j) : s.R i ≤ s.R j := FH.R6.Rj_mon hv.hc hv.h1 h
theorem radius_low (hv : s.Valid) (i : ℕ) : 128 ≤ s.R i := by
  have := radius_mono hv (Nat.zero_le i)
  refine hv.hs.trans (le_trans ?_ this)
  simp [Cst.Rj]

/-- CbB alone admits L1 = L2 = 0 for sides up to 128; above that both sides are positive -/
theorem cube_pos (V : CbB d J) (hV : 128 < V.1.s) : 0 < V.1.L1 ∧ 0 < V.1.L2 := by
  obtain ⟨-,e,w,-⟩ := V.2.1
  have h := (abs_le.1 w).1
  norm_num [b₀] at h
  have : (0:ℝ) < V.1.L1 := by linarith
  have : 0 < V.1.L1 := by exact_mod_cast this
  exact ⟨this,e ▸ this⟩

/-- the hull of a support that contains the reduced cell z is the projection of a small support through z -/
theorem lift_at (hv : s.Valid) (hp : s.Period k d J) (u : (s.S d J hor k).1.ι) {z : Cell}
    (hz : reduceCell d J z ∈ hul (d:=d) (J:=J) ((s.S d J hor k).1.sup u)) :
    ∃ X : Finset Cell, z ∈ X ∧ (cdiam X:ℝ) ≤ 9*s.R k ∧
      hul (d:=d) (J:=J) ((s.S d J hor k).1.sup u) = projection d J X := by
  obtain ⟨i,hi,b,e⟩ := FH.CN.sup_ball s.c s.q.R₀ (s.initial d J hor) k u
  have e : (s.S d J hor k).1.sup u = Bl b (4*s.R i) := e
  have a1 := radius_low hv i
  have a2 := radius_mono hv hi.le
  have hd := hp.hd
  have hJ := hp.hJ
  rw [e] at hz ⊢
  obtain ⟨c,hc,-⟩ := FH.SY.hul_near hz
  have T : Tight d J (hul (Bl (d:=d) (J:=J) b (4*s.R i))) :=
    hull_small (subset_refl _) (by linarith) ⟨c,hc⟩ (lt_min (by linarith) (by linarith))
  obtain ⟨X,tX,zX,pX⟩ := T.represent hz
  exact ⟨X,zX,(flat tX pX.symm (by linarith) (by linarith)).trans (by linarith),pX.symm⟩

/-- **(a) for the stages** -/
theorem support_lift (hv : s.Valid) (hp : s.Period k d J) (V : CbB d J) (hV : 128 < V.1.s) (u : (s.S d J hor k).1.ι)
    (h : ¬ Disjoint ((s.S d J hor k).1.sup u) (cls' (d:=d) (J:=J) V.1)) :
    ∃ X : Finset Cell, V.1.meets X ∧ (cdiam X:ℝ) ≤ 9*s.R k ∧
      hul (d:=d) (J:=J) ((s.S d J hor k).1.sup u) = projection d J X := by
  obtain ⟨z,hq,hz⟩ := meets_hull (cube_pos V hV).1 (cube_pos V hV).2 h
  obtain ⟨X,zX,c,e⟩ := lift_at hv hp u hz
  exact ⟨X,⟨z,zX,hq⟩,c,e⟩

/-- **(b) for the cubes of the bridge** -/
theorem proj_inj_cube (hv : s.Valid) (hp : s.Period k d J) (V : CbB d J) (size : V.1.s ≤ 2*s.R k)
    (hV : 128 < V.1.s) {X Y : Finset Cell} (hX : V.1.meets X) (hY : V.1.meets Y)
    (cX : (cdiam X:ℝ) ≤ 9*s.R k) (cY : (cdiam Y:ℝ) ≤ 9*s.R k)
    (e : projection d J X = projection d J Y) : X = Y := by
  obtain ⟨w1,w2⟩ := cube_width V.2.1 hV.le
  have r := radius_low hv k
  have hd := hp.hd
  have hJ := hp.hJ
  have hl : V.1.len = V.1.s := V.2.1.2.2.2
  exact proj_inj (r:=9*s.R k) (by linarith) (by linarith) (by linarith) hX hY cX cY e

/-- **(c)** -/
theorem phi_zero (hv : s.Valid) {X : Finset Cell} {h : History} {m : FHG.Marks}
    (n : ¬ (X.Nonempty ∧ (cdiam X:ℝ) ≤ 9*s.R k)) : s.Φ k X h m = 0 := by
  let N := sid (s.R k)
  obtain ⟨hN,he⟩ := sid_ge (s.R k)
  have hp : s.Period k N N := ⟨he,he,hN,hN⟩
  rw [← hv.rep k N N hp]
  unfold Data.ΦT FH.R6.prefTB FH.R6.valB
  split_ifs with a hf w
  · rfl
  · refine (tsum_congr fun u => if_neg fun hu => n ⟨hf.1,?_⟩).trans tsum_zero
    obtain ⟨i,hi,b,e⟩ := FH.CN.sup_ball s.c s.q.R₀ (s.initial N N FHG.Fld.zero.hor) k u
    have e : (s.S N N FHG.Fld.zero.hor k).1.sup u = Bl b (4*s.R i) := e
    have a1 := radius_low hv i
    have a2 := radius_mono hv hi.le
    rw [e] at hu
    exact (FH.CN.wid hf hu (by linarith) (by linarith) (by linarith)).trans (by linarith)
  · rfl
  · rfl
end FH.RiskH.NP.Hull
#print axioms FH.RiskH.NP.Hull.meets_hull
#print axioms FH.RiskH.NP.Hull.proj_inj
#print axioms FH.RiskH.NP.Hull.support_lift
#print axioms FH.RiskH.NP.Hull.proj_inj_cube
#print axioms FH.RiskH.NP.Hull.phi_zero

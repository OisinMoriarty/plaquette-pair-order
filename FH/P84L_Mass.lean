/-
Integration of the lateral opening: the moves across the seam are summed with
rate 256 τ d, the other moves are the free moves of the open cube.
-/
import FH.P84L_Point
import FH.P84T_ListMass
open MeasureTheory Filter
open scoped ENNReal
noncomputable section
namespace FH.P84L
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Temporal Classical
open FH.R4 hiding Srt
open FH.P84A
open P84T (Loose Soft pack pack_lst)
open FH.QG.SH.MF (mass mass_eq sorted assign)
local notation "er" => ENNReal.ofReal
variable {d J u : ℕ} {a : ℤ} {δ ε : ℝ} {G G' : FHG.Graph} {N : List Timed} {p : Site}
  {Q : Box} {i k : PA.KT d} {P : Params} {Φ : FHG.MPot}
  {ω : Word → List Timed → ℝ≥0∞}

/-- rate of a move across the seam -/
def rate (P : Params) (d : ℕ) (p : Site) (e : FreeEvent) : ℝ≥0∞ :=
  if Mv d e ∧ Crs d p e then er (P.τ/2) else 0

abbrev Lab := Bool × ℕ × Letter × Letter × Letter × Letter

def seamEv (d : ℕ) (p : Site) (y : Lab) : FreeEvent :=
  .move (if y.1 then ((p.1-1) % d,(y.2.1:ℤ)) else ((y.2.1:ℤ),(p.2-1) % d)) y.1
    y.2.2.1 y.2.2.2.1 y.2.2.2.2.1 y.2.2.2.2.2

def labs (d : ℕ) : Finset Lab := Finset.univ ×ˢ (Finset.range d ×ˢ Finset.univ)

theorem labs_card (d : ℕ) : (labs d).card = 512*d := by
  have l : Fintype.card Letter = 4 := by decide
  have h : (Finset.univ : Finset (Letter × Letter × Letter × Letter)).card = 256 := by
    simp only [Finset.card_univ,Fintype.card_prod,l]
  unfold labs
  rw [Finset.card_product,Finset.card_product,h,Finset.card_range]
  simp; ring

theorem seam_ev (hd : 0 < d) {e : FreeEvent} (m : Mv d e) (c : Crs d p e) :
    ∃ y ∈ labs d, seamEv d p y = e := by
  obtain ⟨x,h,a,b,a',b',rfl,hx,_⟩ := m
  have out : FH.nbr (lf d p x) h ∉ bxS d p := fun m => c (nb_lf hd m)
  have mx := mem_bxS.mp (lf_mem (p:=p) hd x)
  have r := red_lf (p:=p) hd x
  have hx' := (R4.mem_bx x).mp hx
  have r1 : (lf d p x).1 % (d:ℤ) = x.1 := (congrArg Prod.fst r).trans (Int.emod_eq_of_lt hx'.1.1 hx'.1.2)
  have r2 : (lf d p x).2 % (d:ℤ) = x.2 := (congrArg Prod.snd r).trans (Int.emod_eq_of_lt hx'.2.1 hx'.2.2)
  rw [mem_bxS] at out
  cases h
  · have t : (lf d p x).2 = p.2-1+d := by
      simp only [FH.nbr,Bool.false_eq_true,if_false] at out; omega
    rw [t,Int.add_emod_right] at r2
    refine ⟨(false,x.1.toNat,a,b,a',b'),?_,?_⟩
    · simp only [labs,Finset.mem_product,Finset.mem_univ,Finset.mem_range,true_and,and_true]; omega
    · simp only [seamEv,Bool.false_eq_true,if_false,r2,Int.toNat_of_nonneg hx'.1.1]
  · have t : (lf d p x).1 = p.1-1+d := by simp only [FH.nbr,if_true] at out; omega
    rw [t,Int.add_emod_right] at r1
    refine ⟨(true,x.2.toNat,a,b,a',b'),?_,?_⟩
    · simp only [labs,Finset.mem_product,Finset.mem_univ,Finset.mem_range,true_and,and_true]; omega
    · simp only [seamEv,if_true,r1,Int.toNat_of_nonneg hx'.2.1]

theorem rate_sum (hd : 0 < d) (P : Params) (p : Site) :
    ∑' e, rate P d p e ≤ er (256*P.τ*d) := by
  have z : ∀ e ∉ (labs d).image (seamEv d p), rate P d p e = 0 := by
    intro e he
    refine if_neg fun h => he ?_
    obtain ⟨y,hy,rfl⟩ := seam_ev hd h.1 h.2
    exact Finset.mem_image_of_mem _ hy
  rw [tsum_eq_sum z]
  have b : ∀ e ∈ (labs d).image (seamEv d p), rate P d p e ≤ er (P.τ/2) := by
    intro e _
    unfold rate
    split
    · exact le_rfl
    · exact zero_le _
  refine (Finset.sum_le_card_nsmul _ _ _ b).trans ?_
  have c : ((labs d).image (seamEv d p)).card ≤ 512*d := Finset.card_image_le.trans_eq (labs_card d)
  have t := P.hτ
  rw [nsmul_eq_mul]
  refine (mul_le_mul_right' (Nat.cast_le.mpr c) _).trans_eq ?_
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  congr 1
  push_cast; ring

theorem J_const {E : Type} {s t : ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤) (F : Multiset (ℝ × E) → ℝ≥0∞) :
    FH.HX.Sh.J s t (fun M => c * F M) = c * FH.HX.Sh.J s t F := by
  unfold FH.HX.Sh.J
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun ev => lintegral_const_mul' _ _ hc

/-- an injective change of labels -/
theorem J_relabel {E : Type} [Countable E] {s t : ℝ} {q : E → Prop} {φ : E → E}
    (inj : ∀ x y, q x → q y → φ x = φ y → x = y) (F : Multiset (ℝ × E) → ℝ≥0∞) :
    FH.HX.Sh.J s t (fun M => FH.HX.Sh.ind (∀ x ∈ M, q x.2) * F (M.map fun y => (y.1,φ y.2))) ≤
      FH.HX.Sh.J s t F := by
  unfold FH.HX.Sh.J
  refine ENNReal.tsum_le_tsum fun n => ?_
  let h : (Fin n → E) → ℝ≥0∞ := fun ev => ∫⁻ ts in Sx s t n, F (ms ts ev)
  let A : Set (Fin n → E) := {ev | ∀ r, q (ev r)}
  have e (ev : Fin n → E) : (∫⁻ ts in Sx s t n, FH.HX.Sh.ind (∀ x ∈ ms ts ev, q x.2) *
      F ((ms ts ev).map fun y => (y.1,φ y.2))) = A.indicator (fun ev => h (φ ∘ ev)) ev := by
    simp only [ms_map,ms_forall (p:=fun _ e => q e)]
    rw [lintegral_const_mul' _ _ (ind_ne _)]
    by_cases m : ev ∈ A
    · rw [Set.indicator_of_mem m,ind_t (show ∀ r, q (ev r) from m),one_mul]
    · rw [Set.indicator_of_notMem m,ind_f (show ¬ ∀ r, q (ev r) from m),zero_mul]
  simp only [e]
  rw [← tsum_subtype A fun ev => h (φ ∘ ev)]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f:=fun ev : A => φ ∘ ev.1)
    (fun x y k => Subtype.ext (funext fun r => inj _ _ (x.2 r) (y.2 r) (congrFun k r))) h

theorem merged {n m : ℕ} {s : Fin n → ℝ} {t : Fin m → ℝ} (f : Fin n → FreeEvent)
    (g : Fin m → FreeEvent) (hs : StrictMono s) (ht : StrictMono t) (ne : ∀ r, t r ∉ Set.range s) :
    ∃ L, Srt L ∧ (L : Multiset Ev) = ms s f + ms t g ∧ L.Perm (lst s f ++ lst t g) := by
  have nd : ((ms s f + ms t g).map Prod.fst).Nodup := by
    rw [Multiset.map_add]
    have me : ∀ {n : ℕ} (t : Fin n → ℝ) (ev : Fin n → FreeEvent) (r : ℝ),
        r ∈ (ms t ev).map Prod.fst → ∃ i, t i = r := fun t ev r hr => by
      unfold ms at hr; rw [Multiset.map_map] at hr
      obtain ⟨i,-,h⟩ := Multiset.mem_map.1 hr; exact ⟨i,h⟩
    refine Multiset.nodup_add.2 ⟨ms_nodup.2 hs.injective,ms_nodup.2 ht.injective,
      Multiset.disjoint_left.2 fun {r} h3 h4 => ?_⟩
    obtain ⟨i,rfl⟩ := me _ _ _ h3; obtain ⟨j,hj⟩ := me _ _ _ h4
    exact ne j ⟨i,hj.symm⟩
  obtain ⟨N,v,e,mo,h⟩ := srt_ex nd
  refine ⟨lst v e,srt_ofFn e mo,by rw [← h,ms_list],?_⟩
  rw [← Multiset.coe_eq_coe,← Multiset.coe_add,← ms_list,← ms_list,← ms_list,h]

theorem lfE_inj (hd : 0 < d) (x y : FreeEvent) (hx : Mv d x ∧ ¬ Crs d p x)
    (hy : Mv d y ∧ ¬ Crs d p y) (h : lfE d p x = lfE d p y) : x = y := by
  obtain ⟨⟨x,o,a,b,a',b',rfl,mx,_⟩,_⟩ := hx
  obtain ⟨⟨z,o',e,f,e',f',rfl,mz,_⟩,_⟩ := hy
  simp only [lfE,FreeEvent.move.injEq] at h ⊢
  obtain ⟨h,rest⟩ := h
  refine ⟨?_,rest⟩
  have q := congrArg (FHG.redT d) h
  rw [red_lf hd,red_lf hd] at q
  have mx := (R4.mem_bx x).mp mx
  have mz := (R4.mem_bx z).mp mz
  have q1 := congrArg Prod.fst q
  have q2 := congrArg Prod.snd q
  simp only [FHG.redT] at q1 q2
  rw [Int.emod_eq_of_lt mx.1.1 mx.1.2,Int.emod_eq_of_lt mz.1.1 mz.1.2] at q1
  rw [Int.emod_eq_of_lt mx.2.1 mx.2.2,Int.emod_eq_of_lt mz.2.1 mz.2.2] at q2
  exact Prod.ext q1 q2

theorem cube_mass (P : Params) (Φ : FHG.MPot) (d : ℕ) (p : Site) (Q : Box) (G' : FHG.Graph)
    (i k : PA.KT d) (Ls : List Ev) (f : FreeList → ℝ≥0∞) :
    mass Q (fun I => cubeD P Φ d p Q G' i k Ls I * f (pack I)) =
      FHG.kernelF P 0 0 (FHG.PhiOnM Φ Q .open_ G'.marks) Q (perW i) (perW k)
        (FHG.presG Q (wall d p i k Ls) G') f := by
  rw [FH.QG.SH.MF.mass_eq,FHG.kernelF]
  refine tsum_congr fun n => tsum_congr fun e => lintegral_congr fun t => ?_
  dsimp only
  rw [weight_wL,pack_lst]
  rfl

theorem factor_rate (hs : ∀ y ∈ Ls, Mv d y.2 ∧ Crs d p y.2) :
    er (factor P Ls) = (Ls.map fun y => rate P d p y.2).prod := by
  induction Ls with
  | nil => simp [factor]
  | cons y l ih =>
    have h := hs y List.mem_cons_self
    have e : ampL P 0 0 y = P.τ/2 := by
      obtain ⟨x,o,a,b,a',b',r,_⟩ := h.1
      simp [ampL,r,BR.mvE,amplitude]
    have c : factor P (y::l) = P.τ/2 * factor P l := by
      unfold factor; rw [List.map_cons,List.prod_cons,e]
    have t := P.hτ
    rw [c,ENNReal.ofReal_mul (by positivity),ih fun z hz => hs z (List.mem_cons_of_mem _ hz),
      List.map_cons,List.prod_cons]
    congr 1
    exact (if_pos h).symm

/-- What the comparison needs of a test on the slab: it is read by the open cube. -/
structure Seen (d u : ℕ) (a : ℤ) (δ : ℝ) (N : List Timed) (p : Site)
    (ω : Word → List Timed → ℝ≥0∞) (i k : PA.KT d) (c : ℝ≥0∞)
    (f : List Ev → FreeList → ℝ≥0∞) : Prop where
  fin : c ≠ ⊤
  le : ∀ {L Ls Lr : List Ev}, Sorted d p N L Ls Lr →
    (∀ y ∈ L, offset a δ < y.1 ∧ y.1 < offset (a+u) δ) →
    run (slabT d N L) (canonicalWord i) = some (canonicalWord k) →
    ω (canonicalWord i) (slabT d N L) ≤ c * f Ls (pack (fill d p Lr))

theorem Setting.mass (S : Setting d J u a δ ε p Q Φ G G' N) (hu : 0 < u) (hω : LM ω)
    {c B : ℝ≥0∞} {f : List Ev → FreeList → ℝ≥0∞} (se : Seen d u a δ N p ω i k c f)
    (cell : ∀ Ls : List Ev, (∀ y ∈ Ls, Mv d y.2 ∧ Crs d p y.2 ∧ Q.t0 < y.1 ∧ y.1 < Q.t1) →
      FHG.kernelF P 0 0 (FHG.PhiOnM Φ Q .open_ G'.marks) Q (perW i) (perW k)
        (FHG.presG Q (wall d p i k Ls) G') (f Ls) ≤ B) :
    loadedW P (marked Φ fun _ => liftM d J G.marks) d a (a+u) δ N ω i k ≤
      er (Real.exp (19*(d:ℝ)*u)) * c * B * er (Real.exp (256*P.τ*d*u)) := by
  have h0 : 0 < d := by have := S.hd; omega
  have u0 : (0:ℝ) < u := by exact_mod_cast hu
  have t := P.hτ
  have qt := quiet S.pot fun _ => liftM d J G.marks
  have mm := loadedS_mm (P:=P) (a:=a) (b:=a+u) (δ:=δ) (i:=i) (k:=k) (N:=N) (d:=d) qt hω
  set C0 : ℝ≥0∞ := er (Real.exp (19*(d:ℝ)*u)) * c with hC0
  have C0t : C0 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top se.fin
  have ht : (N.map Timed.t).toFinset.toSet.Countable := (Finset.countable_toSet _)
  have len : offset (a+u) δ - offset a δ = u := by unfold offset; push_cast; ring
  unfold loadedW
  rw [shuffleT mm _ _ (p:=fun _ e => Crs d p e) fun _ => MeasurableSet.const _]
  refine le_trans (ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e1 =>
    lintegral_mono_ae (g:=fun _ => C0*B * ∏ r, rate P d p (e1 r))
      ((ae_restrict_iff' (Sx_meas _ _ n)).2 ((ne_ae' ht).mono fun s sN hs => ?_))) ?_
  swap
  · refine (exp_sum (rate P d p) (by linarith) (by positivity) (rate_sum h0 P p) (C0*B)).trans_eq ?_
    rw [len]
  by_cases cr : ∀ r, Crs d p (e1 r)
  swap
  · rw [ind_f cr,zero_mul]; exact zero_le _
  rw [ind_t cr,one_mul]
  have pr : (lst s e1).map (fun y => rate P d p y.2) = List.ofFn fun r => rate P d p (e1 r) := by
    unfold FH.HX.Cu.lst; rw [List.map_ofFn]; rfl
  set κ0 : ℝ≥0∞ := C0 * ∏ r, rate P d p (e1 r) with hκ
  have κt : κ0 ≠ ⊤ := by
    refine ENNReal.mul_ne_top C0t (ENNReal.prod_ne_top fun r _ => ?_)
    unfold rate; split
    · exact ENNReal.ofReal_ne_top
    · exact ENNReal.zero_ne_top
  let W : List Ev → ℝ≥0∞ := fun I => cubeD P Φ d p Q G' i k (lst s e1) I * f (lst s e1) (pack I)
  let U := FH.HX.Sh.up (assign W)
  have step := J_le (a:=offset a δ) (b:=offset (a+u) δ)
    (G:=fun M => FH.HX.Sh.ind (∀ x ∈ M, ¬ Crs d p x.2) *
      loadedS P (marked Φ fun _ => liftM d J G.marks) d a (a+u) δ N ω i k (ms s e1 + M))
    (G':=fun M => κ0 * (FH.HX.Sh.ind (∀ x ∈ M, Mv d x.2 ∧ ¬ Crs d p x.2) * U (M.map fun y => (y.1,lfE d p y.2))))
    (ht.union (Set.countable_range s)) (by
    intro m ts ev hts gen
    dsimp only
    by_cases nc : ∀ x ∈ ms ts ev, ¬ Crs d p x.2
    swap
    · rw [ind_f nc,zero_mul]; exact zero_le _
    rw [ind_t nc,one_mul]
    obtain ⟨L,so,e,q⟩ := merged e1 ev hs.1 hts.1 fun r h => gen r (Or.inr h)
    rw [← e,loadedS_list so]
    by_cases z : loaded P (marked Φ fun _ => liftM d J G.marks) d a (a+u) δ N ω i k L = 0
    · rw [z]; exact zero_le _
    have info : (legal d L ∧ run (slabT d N L) (canonicalWord i) = some (canonicalWord k)) ∧
        factor P L ≠ 0 := by
      unfold loaded at z
      split at z
      next h => exact ⟨h,fun f0 => z (by rw [f0]; simp)⟩
      next => exact absurd rfl z
    have mv := moves_of info.1.1 info.2
    have mem1 : ∀ y ∈ lst s e1, y ∈ L := fun y hy => q.mem_iff.mpr (List.mem_append_left _ hy)
    have mem2 : ∀ y ∈ lst ts ev, y ∈ L := fun y hy => q.mem_iff.mpr (List.mem_append_right _ hy)
    have cl : ∀ y ∈ lst s e1, Crs d p y.2 := lst_forall.2 cr
    have ncl : ∀ y ∈ lst ts ev, ¬ Crs d p y.2 := lst_forall.2 ((ms_forall (p:=fun _ e => ¬ Crs d p e)).1 nc)
    have fr : ∀ y ∈ L, ∀ c ∈ N, y.1 ≠ c.t := by
      intro y hy c hc eq
      have k : y.1 ∈ (N.map Timed.t).toFinset.toSet := by
        rw [eq]; exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (List.mem_map_of_mem hc))
      rcases List.mem_append.mp (q.mem_iff.mp hy) with h|h
      · exact (lst_forall (p:=fun y => y.1 ∉ (N.map Timed.t).toFinset.toSet)).2 sN y h k
      · exact (lst_forall (p:=fun y => y.1 ∉ (N.map Timed.t).toFinset.toSet)).2
          (fun r h => gen r (Or.inl h)) y h k
    have rg : ∀ y ∈ L, offset a δ < y.1 ∧ y.1 < offset (a+u) δ := by
      intro y hy
      rcases List.mem_append.mp (q.mem_iff.mp hy) with h|h
      · exact (lst_forall (p:=fun y => offset a δ < y.1 ∧ y.1 < offset (a+u) δ)).2 hs.2 y h
      · exact (lst_forall (p:=fun y => offset a δ < y.1 ∧ y.1 < offset (a+u) δ)).2 hts.2 y h
    have b := se.le ⟨so,q,mv,cl,ncl,fr⟩ rg info.1.2
    have pt := S.point (P:=P) (ω:=ω) (i:=i) (k:=k) so q cl ncl fr
    have fa : er (factor P (lst s e1)) = ∏ r, rate P d p (e1 r) := by
      rw [factor_rate (d:=d) (p:=p) fun y hy => ⟨mv y (mem1 y hy),cl y hy⟩,pr,List.prod_ofFn]
    have ev2 : U ((ms ts ev).map fun y => (y.1,lfE d p y.2)) =
        W (fill d p (lst ts ev)) := by
      have r : fill d p (lst ts ev) = lst ts (lfE d p ∘ ev) := by
        unfold fill FH.HX.Cu.lst; rw [List.map_ofFn]; rfl
      rw [r,ms_map,ms_list]
      exact sorted (srt_ofFn _ hts.1)
    rw [ev2,ind_t ((ms_forall (p:=fun _ e => Mv d e ∧ ¬ Crs d p e)).2 fun r =>
      ⟨(lst_forall (p:=fun y => Mv d y.2)).1 (fun y hy => mv y (mem2 y hy)) r,
        lst_forall.1 ncl r⟩),one_mul]
    refine pt.trans ?_
    rw [fa]
    refine (mul_le_mul_left' (mul_le_mul_left' b _) _).trans_eq ?_
    simp only [W,hκ,hC0]
    ring)
  refine step.trans ?_
  rw [J_const κt]
  refine (mul_le_mul_left' (J_relabel (q:=fun e => Mv d e ∧ ¬ Crs d p e) (lfE_inj h0) U) _).trans ?_
  have ms' : FH.HX.Sh.J (offset a δ) (offset (a+u) δ) U = FH.QG.SH.MF.mass Q W := by
    unfold FH.QG.SH.MF.mass
    rw [S.domain.low,S.domain.high]
  rw [ms',cube_mass]
  by_cases mv : ∀ r, Mv d (e1 r)
  · refine (mul_le_mul_left' (cell (lst s e1) (lst_forall.2 fun r => ⟨mv r,cr r,?_⟩)) _).trans_eq ?_
    · rw [S.domain.low,S.domain.high]; exact hs.2 r
    · rw [hκ]; ring
  · push_neg at mv
    obtain ⟨r,hr⟩ := mv
    have z : κ0 = 0 := by
      rw [hκ,Finset.prod_eq_zero (Finset.mem_univ r) (if_neg fun h => hr h.1),mul_zero]
    rw [z,zero_mul]; exact zero_le _

#print axioms rate_sum
#print axioms Setting.mass
end FH.P84L

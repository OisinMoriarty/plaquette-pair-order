/-
Opening of the time circle at a+δ with nodes and markers present: the energy of
the periodic run against the energy of the open window which starts at the seam.
-/
import FH.P84A_Span
import FH.P84A_Reading
import FH.P84T_Reroot
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.DT FH.DT.Mirror FH.DT.Temporal Classical
open FH.R4 hiding Srt
open P84T (Soft Loose reroot terms_ok)
variable {d J : ℕ} {a : ℤ} {δ ε : ℝ} {G : FHG.Graph} {T : List Timed} {i j : PA.KT d}
  {X : Finset Cell} {Φ : FHG.MPot} {x : Site} {t : ℝ}

/-- A small box whose lower corner is the seam. Only its corner is used. -/
def seamBox (a : ℤ) (δ : ℝ) : Box :=
  ⟨0,0,1,1,offset a δ,1/2,1,⟨(0,0),false,false,false⟩,by norm_num⟩

/-- The box whose centred domain is [0,d)² × [a,a+J). -/
def centreBox (d J : ℕ) (a : ℤ) : Box :=
  ⟨(d:ℤ)/4,(d:ℤ)/4,1,1,((a+(J:ℤ)/4:ℤ):ℝ),1,1,⟨(0,0),false,false,false⟩,one_pos⟩

theorem seam_place (hd : 8 ≤ d) (dJ : d ≤ J) (lo : -(d:ℤ) < a) (hi : a < d)
    (δ0 : 0 < δ) (δ1 : δ < 1) : Place d J (seamBox a δ) := by
  have h : (8:ℝ) ≤ d := by exact_mod_cast hd
  have k : (d:ℝ) ≤ J := by exact_mod_cast dJ
  have l : -(d:ℝ) < a := by exact_mod_cast lo
  have u : (a:ℝ)+1 ≤ d := by exact_mod_cast (show a+1 ≤ (d:ℤ) by omega)
  refine ⟨by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · change 1 < d; omega
  · change 1 < d; omega
  · change (1/2:ℝ) < J; linarith
  · intro x hx
    simp only [seamBox,Box.sites,Finset.mem_product,Finset.mem_Ico] at hx
    omega
  · change -(J:ℝ) ≤ a+δ; linarith
  · change (a:ℝ)+δ+1/2 < 2*J; linarith

theorem centre_box (hd : 8 ≤ d) (dJ : d ≤ J) (lo : -(d:ℤ) < a) (hi : a < d) :
    Centered d J (centreBox d J a) := by
  have j : ((J:ℤ)/4)*4 ≤ J := Int.ediv_mul_le _ (by norm_num)
  have j0 : 0 ≤ (J:ℤ)/4 := by positivity
  refine ⟨⟨by omega,by omega,?_,?_,?_,?_,?_,?_⟩,hd,dJ,?_,?_,?_,?_⟩
  · change 1 < d; omega
  · change 1 < d; omega
  · change (1:ℝ) < J; exact_mod_cast (show 1 < J by omega)
  · intro x hx
    simp only [centreBox,Box.sites,Finset.mem_product,Finset.mem_Ico] at hx
    omega
  · change -(J:ℝ) ≤ ((a+(J:ℤ)/4:ℤ):ℝ)
    exact_mod_cast (show -(J:ℤ) ≤ a+(J:ℤ)/4 by omega)
  · change ((a+(J:ℤ)/4:ℤ):ℝ)+1 < 2*J
    exact_mod_cast (show a+(J:ℤ)/4+1 < 2*(J:ℤ) by omega)
  · change 4*1 ≤ d; omega
  · change 4*1 ≤ d; omega
  · change 4*(1:ℝ) ≤ d; exact_mod_cast (show 4*1 ≤ d by omega)
  · simp [corner,centreBox,Box.sites]

theorem centre_region (d J : ℕ) (a : ℤ) :
    regionT d J (centreBox d J a) = sites d ×ˢ Finset.Ico a (a+J) := by
  have o : originT d J (centreBox d J a) = ((0,0),a) := by
    simp only [originT,centreBox,Int.floor_intCast,sub_self,add_sub_cancel_right]
  rw [regionT,o]
  congr 1

/-- On the seam box the chart is reduction, and times are read as they are. -/
theorem seam_site (hd : 0 < d) (x : Site) : readSite d (seamBox a δ) x = redT d x := by
  have h : redT d x ∈ bxS d (corner (seamBox a δ)) := by
    have := (PA.mem_dom (d:=d)).mp (red_bx hd x)
    rw [mem_bxS]
    simpa [corner,seamBox] using this
  exact (lf_eq (p:=corner (seamBox a δ)) hd h).mpr (red_red x).symm

theorem seam_time (hJ : 0 < J) (h : offset a δ < t ∧ t ≤ offset a δ+J) :
    readTime J (seamBox a δ) t = t := cycleTime_unique hJ h

theorem chain_canonical (hd : 0 < d) {A : List Timed} (hA : InRegion (sites d) A)
    (r : run A (perW j) = some (perW j)) :
    run A (canonicalWord j) = some (canonicalWord j) := by
  rw [run_iff] at r ⊢
  intro x
  by_cases hx : x ∈ sites d
  · rw [canonical_on j hx]; exact r x
  have e : TV A x = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
    obtain ⟨p,hp,u,hu,f,_⟩ := mem_TV.mp hq
    exact hx (f ▸ hA p hp u hu)
  rw [e]
  rfl

theorem word_canonical {A : List Timed} (n : Nice ⟨perW j,A⟩) (m : Nice ⟨canonicalWord j,A⟩)
    (t : ℝ) (hx : x ∈ sites d) :
    wordAt (canonicalWord j) A t x = wordAt (perW j) A t x := by
  have p := nice_word n t x
  have q := nice_word m t x
  change _ = chain _ (canonicalWord j x) at q
  rw [canonical_on j hx] at q
  exact Option.some.inj (q.trans p.symm)

theorem opening_region (p : Place d J (seamBox a δ)) (T : List Timed) :
    InRegion (sites d) (opening d J (seamBox a δ) T) := by
  intro q hq u hu
  obtain ⟨r,_,rfl⟩ := List.mem_map.mp ((FH.Fin.chron_perm _).mem_iff.mp hq)
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hu
  change readSite d (seamBox a δ) v.x ∈ _
  rw [seam_site p.pos]
  exact red_bx p.pos _

theorem Indexed.open_agree (p : Place d J (seamBox a δ)) (δ0 : 0 < δ) (δ1 : δ < 1)
    (g : Regular d J T) (h : Indexed d J (seamBox a δ) T i j)
    (lo : -(J:ℤ) ≤ a) (hi : a ≤ J)
    (c : contained d (a+1) (a+J) X) (m : share d X ≠ 0) :
    AgreeOn X (liftH d J (perW i) T)
      (localH d X ⟨canonicalWord j,opening d J (seamBox a δ) T⟩) := by
  have reg := opening_region p T
  have n0 : Nice ⟨perW j,opening d J (seamBox a δ) T⟩ := (g.opened p).nice (h.forward p g)
  have n1 : Nice ⟨canonicalWord j,opening d J (seamBox a δ) T⟩ :=
    (g.opened p).nice (chain_canonical p.pos reg (h.forward p g))
  have wx : ∀ z ∈ X, winS d z.1 := fun z hz => by
    have k := in_band m c.2.1 hz
    simp only [band,Finset.mem_product,Finset.mem_Ico] at k
    unfold winS
    omega
  have tm : ∀ z ∈ X, ∀ t ∈ cellTime z.2,
      (offset a δ < t ∧ t ≤ offset a δ+J) ∧ covered J t := by
    intro z hz t ht
    obtain ⟨u,v⟩ := c.2.2 z hz
    have u' : (a:ℝ)+1 ≤ z.2 := by exact_mod_cast u
    have v' : (z.2:ℝ)+1 ≤ a+J := by exact_mod_cast (show z.2+1 ≤ a+(J:ℤ) by omega)
    have l' : -(J:ℝ) ≤ a := by exact_mod_cast lo
    have h' : (a:ℝ) ≤ J := by exact_mod_cast hi
    have j0 : (0:ℝ) < J := by exact_mod_cast p.hJ
    have pl := p.hi
    change offset a δ+1/2 < 2*J at pl
    have q := ht.1
    have r := ht.2
    unfold offset covered at *
    exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
  refine P84T.agree_cells (g.nice_cover p.pos p.hJ h.closed) (nice_map _ n1)
    (fun z hz t ht => ?_) (fun z hz v hv => ?_)
  · obtain ⟨u,k⟩ := tm z hz t ht
    refine (h.read_word p g (wx z hz) k).trans ?_
    rw [seam_time p.hJ u,seam_site p.pos]
    refine Eq.trans ?_ (chart_word _ c.2.1 hz t).symm
    exact (word_canonical n0 n1 t (red_bx p.pos _)).symm
  · obtain ⟨u,k⟩ := tm z hz v.1 hv
    refine (g.read_entry p (wx z hz) k (perW i)).trans ?_
    rw [seam_time p.hJ u,seam_site p.pos,chart_tv _ c.2.1 hz]

theorem share_region (h : contained d (a+1) (a+J) X) (dJ : d ≤ J) :
    kap d J (regionT d J (centreBox d J a)) X = share d X := by
  have e : X ∩ (sites d ×ˢ Finset.Ico a (a+J)) = X.filter (fun z => z.1 ∈ sites d) := by
    ext z
    rw [Finset.mem_inter,Finset.mem_filter]
    refine and_congr_right fun hz => ?_
    rw [Finset.mem_product,Finset.mem_Ico]
    exact and_iff_left ⟨by have := (h.2.2 z hz).1; omega,(h.2.2 z hz).2⟩
  rw [centre_region,kap,if_pos ⟨h.1,lt_min h.2.1 (h.2.1.trans_le dJ)⟩,e]
  rfl

/-- Opening costs two planes of supports, with nodes and markers present. -/
theorem open_energy (hΦ : FHGR.U.PotOkM ε Φ) (loose : Loose Φ) (even : Even d)
    (hd : 8 ≤ d) (dJ : d ≤ J) (lo : -(d:ℤ) < a) (hi : a < d) (δ0 : 0 < δ) (δ1 : δ < 1)
    (b : Based d J G) (g : Regular d J T) (h : Indexed d J (seamBox a δ) T i j) :
    |PhiT Φ d J (perW i) T G.marks -
      energy (marked Φ fun _ => liftM d J G.marks) d (a+1) (a+J)
        ⟨canonicalWord j,opening d J (seamBox a δ) T⟩| ≤ 18*(d:ℝ)^2 := by
  have p := seam_place hd dJ lo hi δ0 δ1
  have q := centre_box hd dJ lo hi
  have s := Soft.of hΦ
  let K := liftH d J (perW i) T
  let M := liftM d J G.marks
  let H : History := ⟨canonicalWord j,opening d J (seamBox a δ) T⟩
  let R := regionT d J (centreBox d J a)
  let Ψ := marked Φ fun _ => M
  have w := quiet hΦ fun _ => M
  rw [reroot s loose even q g b h.closed]
  obtain ⟨β,r⟩ := envelope hΦ.toPotOkM
  have f1 := terms_ok s d J R K M
  have f2 := w.summed d (a+1) (a+J) H
  unfold P84T.TM energy
  change |(∑' X, kap d J R X * Φ X K M) - ∑' X, contribution Ψ d (a+1) (a+J) H X| ≤ _
  rw [← f1.tsum_sub f2]
  have z := r.charge (f:=fun X => kap d J R X * Φ X K M -
      contribution Ψ d (a+1) (a+J) H X) (plane d a ∪ plane d (a+J)) zero_le_one (by
    intro X hx
    beta_reduce at hx ⊢
    by_cases c : contained d (a+1) (a+J) X
    · exfalso
      apply hx
      unfold contribution
      rw [if_pos c,share_region c dJ]
      by_cases m : share d X = 0
      · rw [m,zero_mul,zero_mul,sub_self]
      rw [show Φ X K M = Ψ X (localH d X H) [] from
        hΦ.reads X _ _ _ _ (h.open_agree p δ0 δ1 g (by omega) (by omega) c m) rfl,sub_self]
    rw [show contribution Ψ d (a+1) (a+J) H X = 0 from if_neg c,sub_zero] at hx ⊢
    have k := left_ne_zero_of_mul hx
    have conn : FH.B.Conn X := by
      by_contra n
      exact right_ne_zero_of_mul hx (hΦ.conn X n _ _)
    obtain ⟨small,y,hy,yX⟩ := kap_mem k
    rw [show R = _ from centre_region d J a,Finset.mem_product,Finset.mem_Ico] at hy
    have dX : 4*cdiam X < d := small.trans_le (min_le_left _ _)
    have m : share d X ≠ 0 := by
      unfold share
      exact div_ne_zero (by exact_mod_cast (Finset.card_pos.mpr
        ⟨y,Finset.mem_filter.mpr ⟨yX,hy.1⟩⟩).ne')
        (by exact_mod_cast (Finset.card_pos.mpr ⟨y,yX⟩).ne')
    have hit : ∃ x ∈ plane d a ∪ plane d (a+J), x ∈ X := by
      obtain ⟨v,vX,o⟩ : ∃ v ∈ X, v.2 < a+1 ∨ a+J ≤ v.2 := by
        by_contra! n
        exact c ⟨⟨y,yX⟩,dX,fun v hv => by have := n v hv; omega⟩
      rcases o with o|o
      · rcases (show v.2 ≤ a by omega).lt_or_eq with l|l
        · obtain ⟨x,hx,xX⟩ := meet_plane m dX conn vX yX l hy.2.1
          exact ⟨x,Finset.mem_union_left _ hx,xX⟩
        exact ⟨v,Finset.mem_union_left _ (Finset.mem_product.2
          ⟨in_band m dX vX,Finset.mem_singleton.2 l⟩),vX⟩
      · obtain ⟨x,hx,xX⟩ := meet_plane m dX conn yX vX hy.2.2 o
        exact ⟨x,Finset.mem_union_right _ hx,xX⟩
    obtain ⟨x,hx,xX⟩ := hit
    refine ⟨x,hx,xX,?_⟩
    rw [one_mul,abs_mul]
    exact ((mul_le_of_le_one_left (abs_nonneg _) (kap_le _ _ _ _)).trans (r.major X _ _)).trans
      (r.scale X))
  refine z.2.trans ?_
  rw [one_mul]
  have cc : ((plane d a ∪ plane d (a+J)).card:ℝ) ≤ (9*d^2+9*d^2:ℕ) := by
    exact_mod_cast (Finset.card_union_le _ _).trans_eq (by rw [plane_card,plane_card])
  exact cc.trans_eq (by push_cast; ring)

#print axioms Indexed.open_agree
#print axioms open_energy
end FH.P84A

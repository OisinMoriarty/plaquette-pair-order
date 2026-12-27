/-
Energy at every rate and field from one chart of the torus to itself that may cross both seams.
Turn speaks of trial lists, kernels in one cube and primitive labels, not of stages.
The real history contains whole moves with one end in X; the comparison history shows such a
move as a prescribed half. The last clause of Turn relates these two renderings.
-/
import FH.CY_HFeed
import FH.CN_Can
import FH.P84A_CopyList
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.CY.GT
open FH.R6 FH.C FH.HI FH.PA
open FH.R6.CN
open FH.CN (CstLC LCbrS ChT Sc fits_small canB6_of crd cdf_small LocI FR fam0)
open FH.PB (Spn F0B Shw MkB HB Can unB dP_tri dP_symm)
open FH.RiskH.Prim (hit)
open FH.PD (hc)
open FHG (Fix3 Par Thr tcells)
open FHGR.U (Adm3)
open FH.SY (z0 hul_near)
variable {d J : ℕ} [NeZero d] [NeZero J]

theorem cdf_period (p : ℕ) [NeZero p] (u v : ℤ) :
    cdf p ((((u % p).toNat : ℕ):ℝ) - (((v % p).toNat : ℕ):ℝ)) = cdf p (((u-v : ℤ)):ℝ) := by
  have hp : (p:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hp' : (p:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have e (u : ℤ) : (((u % p).toNat : ℕ):ℝ) = u - p*((u/(p:ℤ):ℤ):ℝ) := by
    have h : (((u % p).toNat : ℕ):ℤ) = u - p*(u/(p:ℤ)) := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hp),Int.emod_def]
    exact_mod_cast h
  rw [e,e]
  unfold cdf
  have h : ((u:ℝ)-p*((u/(p:ℤ):ℤ):ℝ)-(v-p*((v/(p:ℤ):ℤ):ℝ)))/p =
      ((u-v:ℤ):ℝ)/p - ((u/(p:ℤ)-v/(p:ℤ):ℤ):ℝ) := by
    push_cast
    field_simp
    ring
  rw [h,round_sub_intCast]
  push_cast
  ring

/-- A small support whose projection is the hull of a ball is not wider than the ball. -/
theorem flat {X : Finset Cell} (hX : Tiny d J X) {b : ℝ × ℝ × ℝ} {ρ : ℝ}
    (h : hul (Bl (d := d) (J := J) b ρ) = projection d J X)
    (h1 : 8*ρ+24 ≤ d) (h2 : 8*ρ+24 ≤ J) : (cdiam X : ℝ) ≤ 2*ρ+2 := by
  have hs := hX.2
  rw [lt_min_iff] at hs
  have sd : (4*cdiam X:ℝ) < d := by exact_mod_cast hs.1
  have sJ : (4*cdiam X:ℝ) < J := by exact_mod_cast hs.2
  have r0 : 0 ≤ ρ ∨ ρ < 0 := le_or_gt 0 ρ
  have near : ∀ z ∈ X, dP d J (pos (z0 (reduceCell d J z))) b ≤ ρ+1 := by
    intro z hz
    have m : reduceCell d J z ∈ hul (Bl (d:=d) (J:=J) b ρ) := by
      rw [h]
      exact Finset.mem_image_of_mem _ hz
    obtain ⟨c,hc,e⟩ := hul_near m
    exact (dP_tri _ _ _).trans (by linarith [(Finset.mem_filter.1 hc).2])
  have key : ∀ z ∈ X, ∀ z' ∈ X, (cdist z z' : ℝ) ≤ 2*ρ+2 := by
    intro z hz z' hz'
    have D := (dP_tri _ b _).trans (add_le_add (near z hz) ((dP_symm b _).le.trans (near z' hz')))
    have D' : dP d J (pos (z0 (reduceCell d J z))) (pos (z0 (reduceCell d J z'))) ≤ 2*ρ+2 := by
      linarith
    obtain ⟨c1,c2,c3⟩ := crd hz hz'
    have q (p : ℕ) [NeZero p] (u v : ℤ) (hp : 8*ρ+24 ≤ p) (hd : (4*cdiam X:ℝ) < p)
        (hu : |u-v| ≤ cdiam X)
        (hh : |cdf p ((((u % p).toNat : ℕ):ℝ) - (((v % p).toNat : ℕ):ℝ))| ≤ 2*ρ+2) :
        |((u-v:ℤ):ℝ)| ≤ 2*ρ+2 := by
      rw [cdf_period] at hh
      refine cdf_small (NeZero.pos p) hh ?_
      have : |((u-v:ℤ):ℝ)| ≤ cdiam X := by exact_mod_cast hu
      linarith
    have E1 := q d z.1.1 z'.1.1 h1 sd c1 (by
      have := (le_max_left _ _).trans D'
      simpa [pos,z0,reduceCell,tp] using this)
    have E2 := q d z.1.2 z'.1.2 h1 sd c2 (by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans D'
      simpa [pos,z0,reduceCell,tp] using this)
    have E3 := q J z.2 z'.2 h2 sJ c3 (by
      have := ((le_max_right _ _).trans (le_max_right _ _)).trans D'
      simpa [pos,z0,reduceCell,PA.tj] using this)
    have na (u : ℤ) : ((u.natAbs:ℕ):ℝ) = |(u:ℝ)| := by rw [Nat.cast_natAbs,Int.cast_abs]
    unfold cdist
    push_cast [Nat.cast_max]
    exact max_le (max_le (by rw [na]; exact E1) (by rw [na]; exact E2)) (by rw [na]; exact E3)
  have n0 : 0 ≤ 2*ρ+2 := by
    obtain ⟨z,hz⟩ := hX.1
    exact (Nat.cast_nonneg _).trans (key z hz z hz)
  have : cdiam X ≤ ⌊2*ρ+2⌋₊ :=
    Finset.sup_le fun z hz => Finset.sup_le fun z' hz' => Nat.le_floor (key z hz z' hz')
  exact (Nat.cast_le.2 this).trans (Nat.floor_le n0)

open Classical in
/-- No pin acts in a mark-free support at rate zero: each physical node ends some edge. -/
theorem free_support {G : FHG.Graph} (hG : FHG.GraphOkT d J G) {n : ℕ} {ev : Fin n → EvT d}
    (hev : ∀ i, (ev i).1.isPin = false) (w : PA.KT d) (ts : Fin n → ℝ) {X : Finset Cell}
    (hX : Disjoint (hit (FHG.liftM d J G.marks)) X) :
    ¬ pinIn X (trial d J w G ts ev).lift := by
  rintro ⟨a,ha,hp,u,hu,z,hz,e,ht⟩
  change a ∈ chron (FH.P84A.copies d J (trial d J w G ts ev).base) at ha
  replace ha := FH.P84A.mem_copies.mp ((FH.R4.chron_perm _).mem_iff.mp ha)
  obtain ⟨o,_,ho,q,hq,rfl⟩ := ha
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨v,_,hv⟩ := List.mem_filterMap.mp hq
    change (G.node v).timed? = some q at hv
    obtain ⟨hu,hwin⟩ := List.mem_filter.mp hu
    obtain ⟨u₀,hu₀,rfl⟩ := List.mem_map.mp hu
    have hwin := of_decide_eq_true hwin
    have hphys : (G.node v).isPhys = true := by
      cases h : G.node v <;> simp_all [FHG.Node.timed?,FHG.Node.isPhys]
    have hsite : u₀.x = (G.node v).site ∧ q.t = (G.node v).time := by
      cases h : G.node v with
      | station x j => rw [h] at hv; simp [FHG.Node.timed?] at hv
      | phys x t a b s c =>
        rw [h] at hv
        obtain rfl := Option.some.inj hv
        simp at hu₀
        exact ⟨by rw [hu₀]; rfl,rfl⟩
    have hm : ((G.node v).site,(G.node v).time) ∈ G.marks := by
      obtain ⟨f,hf⟩ := hG.inc v hphys
      refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,List.mem_finRange _,?_⟩)
      rcases hf with rfl | rfl <;> simp
    have hJ0 : 0 < J := NeZero.pos J
    have hd := (FH.R4.mem_tc (d:=d) (J:=J) ((G.node v).site,0)).mp (by
      simp only [tcells,Finset.mem_product]
      exact ⟨(hG.dom v).1,by simp [hJ0]⟩)
    simp only at hd
    have hd0 : 0 < d := NeZero.pos d
    have ho1 : -2 ≤ o.1 ∧ o.1 ≤ 2 ∧ -2 ≤ o.2.1 ∧ o.2.1 ≤ 2 := by
      have hw : FHG.winS d (FHG.shU d o u₀).x := hwin
      rw [show (FHG.shU d o u₀).x = (u₀.x.1+o.1*d,u₀.x.2+o.2.1*d) from rfl,hsite.1] at hw
      obtain ⟨a1,a2,a3,a4⟩ := hw
      have d0 : (0:ℤ) < d := by exact_mod_cast hd0
      refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [hd.1.1.1,hd.1.1.2,hd.1.2.1,hd.1.2.2]
    have hh : ((FHG.shU d o u₀).x,q.t+o.2.2*J) ∈ FHG.liftM d J G.marks := by
      refine List.mem_flatMap.mpr ⟨o,(FH.R4.mem_cps (by norm_num)).mpr
        ⟨⟨ho1.1,ho1.2.1⟩,⟨ho1.2.2.1,ho1.2.2.2⟩,ho⟩,?_⟩
      exact List.mem_map.mpr ⟨_,hm,by rw [← hsite.1,← hsite.2]; rfl⟩
    have hz' : z ∈ hit (FHG.liftM d J G.marks) :=
      List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨_,hh,Prod.ext e.symm (Int.floor_eq_iff.mpr ⟨ht.1,ht.2⟩)⟩)
    exact Finset.disjoint_left.mp hX hz' hz
  · obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).mp hq
    exact Bool.noConfusion ((hev i).symm.trans hp)

/-- A chart about X, on both sides of a seam if X crosses it, onto its standard place in the
same torus, and the correspondence of the real history with every history that shows its lift. -/
def TurnAt (P : Params) (hor : Bool) (g ρ₀ ρ : ℝ) (F₀ : Fam (pmC d J P hor) g)
    (X : Finset Cell) : Prop :=
  ∃ (I : LocI (pmC d J P hor) (pmC d J P hor) g ρ₀ ρ) (r : F₀.ι → F₀.ι → Prop), FR I F₀ F₀ r ∧
    (∀ S : Finset (RC d J), hul S = projection d J X → S ⊆ I.W) ∧
    (∀ S : Finset (RC d J), hul S = img d J X → S ⊆ I.W') ∧
    (∀ S : Finset (RC d J), S ⊆ I.W →
      (hul S = projection d J X ↔ hul (d:=d) (J:=J) (S.image I.φ) = img d J X)) ∧
    ∀ (G : Finset (MkB d J)) (Γ : FHG.Graph), FHG.GraphOkT d J Γ → Fits G Γ →
    ∀ w n (ev : Fin n → EvT d) ts, Regular g G ev ts →
    ∀ k : Can J (hc (unB G) w ev ts), cls J (hc (unB G) w ev ts) →
    Disjoint (hit (FHG.liftM d J Γ.marks)) X →
      let h := (trial d J w Γ ts ev).lift.shift (sA d X) (sT J X)
      (∃ ω : HB d J, Shw (Sc d J X) h ω) ∧
      ∀ ω : HB d J, Shw (Sc d J X) h ω → ∀ S : Finset (RC d J), hul S = projection d J X →
        I.HR S (⟨_,k⟩,∅) (ω,∅)

variable [FHGR.U.Item3]

/-- Turn charts for the actual primitive families. No stage, no estimate and no (LC) occurs. -/
def Turn (D : Local) (b : SBas D) (cst : CstF) (t : Fix3 → Thr) : Prop :=
  ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
  ∀ (μ m g : ℝ) (k : ℕ), 0 ≤ g → g ≤ 1 →
  ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J →
    200*FHG.Rj F q (k+1) ≤ d → 200*FHG.Rj F q (k+1) ≤ J →
  ∀ X : Finset Cell, OpenCell d J X → (cdiam X:ℝ) ≤ 9*FHG.Rj F q k →
    TurnAt (Pm' D F q μ m) hor g q.R₀ (FHG.Rj F q k)
      (famC (F0B b q.ε (Pm' D F q μ m) hor d J (cq cst F q).κ g)) X

omit [FHGR.U.Item3] in
theorem marks_empty {X : Finset Cell} {M : FHG.Marks} (h : Disjoint (hit M) X) :
    mrX d J (Sc d J X) (mkS (sA d X) (sT J X) M) = ∅ := by
  have e := FH.R6.mrX_shift (d:=d) (J:=J) (X:=X) (mk:=M) (mk':=[]) (by
    rw [List.filter_nil,List.filter_eq_nil_iff]
    intro p hp hx
    exact Finset.disjoint_left.mp h
      (List.mem_toFinset.mpr (List.mem_map_of_mem hp)) (of_decide_eq_true hx))
    (sA d X) (sT J X)
  rw [e]
  simp [mrX,mkS]

/-- C.11(d) on the torus itself, at every rate in [0,1] and every small complex field. -/
theorem energy_at {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF}
    {t1 t3 t5 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (h3 : ChT D b cst t3)
    (h5 : Turn D b cst t5) :
    ∃ t : Fix3 → Thr, ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) →
    ∀ (μ m : ℝ) (k : ℕ) (y : FHG.Fld) (g : ℝ), 0 ≤ g → g ≤ 1 →
    ‖FH.W.cx y‖ ≤ (cq cst F q).del q.R₀ k →
    ∀ (d J : ℕ) [NeZero d] [NeZero J], Even d → Even J →
      200*FHG.Rj F q k ≤ d → 200*FHG.Rj F q k ≤ J →
      Exposed (Pm' D F q μ m) g y.hor y (stB D b cst F q μ m d J y.hor g k).1
        (prefB D b cst F q μ m k y g) := by
  classical
  obtain ⟨tc,hc⟩ := canB6_of hD h1 h3
  obtain ⟨Cv,hv,h1⟩ := h1
  let R : Cst → ℝ := fun c =>
    if h : c.Ok ∧ 256 ≤ c.Cv then (FH.CN.sinvC c h.1 h.2).choose else 0
  refine ⟨fun F => (((t1 F).sup (t5 F)).sup (tc F)).sup
    ⟨0,fun a b' r e => max 2800 (R (cst F a b' r e)),1,one_pos⟩,?_⟩
  intro F hF hτ q hq μ m k y g g0 g1 hy d J _ _ ed eJ hd hJ G Γ hΓ hG w n ev ts hr kc hcl X hX hdis
  rw [← hc F hF hτ q hq.left.right μ m k y g g0 g1 hy d J ed eJ hd hJ]
  obtain ⟨C4,-,h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨ok,cv,-⟩,e1,-⟩,-⟩ := h1 q hq.left.left.left
  set c := cq cst F q with hcdef
  have hbig : max 2800 (R c) ≤ q.R₀ := hq.right.R.2
  have R28 : 2800 ≤ q.R₀ := (le_max_left _ _).trans hbig
  have hR : R c ≤ q.R₀ := (le_max_right _ _).trans hbig
  have hgood : c.Ok ∧ 256 ≤ c.Cv := ⟨ok,by rw [cv]; exact hv⟩
  have hR' : R c = (FH.CN.sinvC c hgood.1 hgood.2).choose := dif_pos hgood
  obtain ⟨-,sv⟩ := (FH.CN.sinvC c hgood.1 hgood.2).choose_spec
  rw [hR'] at hR
  have eR : ∀ k, c.Rj q.R₀ k = FHG.Rj F q k := fun k => by
    unfold FH.C.Cst.Rj FHG.Rj
    rw [e1]
  have mo : ∀ i j, i ≤ j → FHG.Rj F q i ≤ FHG.Rj F q j := fun i j h =>
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hF.ok.s.2.1.le h) (by linarith)
  have R0' : FHG.Rj F q 0 = q.R₀ := by unfold FHG.Rj; rw [pow_zero,mul_one]
  have R2 : ∀ i, 2800 ≤ FHG.Rj F q i := fun i => R28.trans (R0' ▸ mo 0 i (Nat.zero_le _))
  have κ0 : 0 ≤ c.κ := by have := ok.k; have := le_max_right c.Ccl 0; linarith
  have np : ¬ (g = 0 ∧ pinIn X (trial d J w Γ ts ev).lift) := fun h =>
    free_support hΓ (hr.pins h.1) w ts hdis h.2
  have mark := marks_empty (d:=d) (J:=J) hdis
  rcases k with _ | k
  · have z : classValue (stB D b cst F q μ m d J y.hor g 0).1 ⟨_,kc⟩ ∅ (FH.W.cx y)
        (projection d J X) = 0 := by
      haveI : IsEmpty (stB D b cst F q μ m d J y.hor g 0).1.ι := inferInstanceAs (IsEmpty Empty)
      exact tsum_empty
    rw [z]
    unfold prefTB valB
    split_ifs
    · haveI : IsEmpty (stB D b cst F q μ m d J y.hor g 0).1.ι := inferInstanceAs (IsEmpty Empty)
      exact tsum_empty.symm
    · rfl
    · rfl
  have big : ∀ u, (∃ i, i < k+1 ∧ ∃ b', (stB D b cst F q μ m d J y.hor g (k+1)).1.sup u =
      Bl b' (4*FHG.Rj F q i)) := by
    intro u
    obtain ⟨i,hi,b',e⟩ := FH.CN.sup_ball c q.R₀
      (famC (F0B b q.ε (Pm' D F q μ m) y.hor d J c.κ g)) (k+1) u
    exact ⟨i,hi,b',by rw [← eR]; exact e⟩
  by_cases hsmall : (cdiam X:ℝ) ≤ 9*FHG.Rj F q k
  swap
  · have z : classValue (stB D b cst F q μ m d J y.hor g (k+1)).1 ⟨_,kc⟩ ∅ (FH.W.cx y)
        (projection d J X) = 0 := by
      refine (tsum_congr fun u => if_neg fun hu => hsmall ?_).trans tsum_zero
      obtain ⟨i,hi,b',e⟩ := big u
      rw [e] at hu
      have a1 := R2 i
      have a2 := mo i (k+1) hi.le
      exact (flat hX.tiny hu (by linarith) (by linarith)).trans
        (by linarith [mo i k (by omega)])
    rw [z]
    unfold prefTB
    rw [if_neg np]
    split_ifs with hf
    · unfold valB
      split_ifs with hw
      · refine ((tsum_congr fun u => if_neg fun hu => hsmall ?_).trans tsum_zero).symm
        obtain ⟨i,hi,b',e⟩ := big u
        rw [e] at hu
        have a1 := R2 i
        have a2 := mo i (k+1) hi.le
        exact (FH.CN.wid hf hu (by linarith) (by linarith) (by linarith)).trans
          (by linarith [mo i k (by omega)])
      · rfl
    · rfl
  have r3 := R2 k
  have r4 := mo k (k+1) (Nat.le_succ k)
  have hf : fits d J X := fits_small hX.tiny.1
    (by have : (4*cdiam X+16:ℝ) ≤ d := by linarith
        exact_mod_cast this)
    (by have : (4*cdiam X+16:ℝ) ≤ J := by linarith
        exact_mod_cast this)
  obtain ⟨I,r,hF0,w1,w2,w3,w4⟩ := h5 F hF hτ q hq.left.left.right μ m g k g0 g1 d J y.hor ed eJ
    hd hJ X hX hsmall
  obtain ⟨w4,w5⟩ := w4 G Γ hΓ hG w n ev ts hr kc hcl hdis
  have n4 : 4 ≤ d := by exact_mod_cast (show (4:ℝ) ≤ d by linarith)
  have F1 := fun a => fam0 (J:=J) hD b hq.left.left.left.e.1 (Pm' D F q μ m) y.hor ed n4 c κ0 g R28 a
  have v1 := sv q.R₀ hR d J (Pm' D F q μ m) y.hor g _ (fun a => (F1 a).1) (fun a => (F1 a).2)
  obtain ⟨ru,rf,hU,-⟩ := FH.CN.stage_iso I c q.R₀ hF0 (k+1)
    (fun i hi => by rw [eR]; exact ⟨R0' ▸ mo 0 i (Nat.zero_le _),mo i k (by omega),by linarith [R2 i]⟩)
    (fun i _ => v1 i) (fun i _ => v1 i) (k+1) le_rfl
  unfold prefTB
  rw [if_neg np,if_pos hf,mark]
  unfold valB
  rw [dif_pos w4]
  unfold classValue
  refine hU.bi.tsum (fun u hu => w1 _ (by by_contra h; exact hu (if_neg h)))
    (fun u hu => w2 _ (by by_contra h; exact hu (if_neg h))) fun u u' huu => ?_
  obtain ⟨s1,s2⟩ := hU.sub u u' huu
  have key := w3 _ s1
  have s3 : hul (d:=d) (J:=J) ((stB D b cst F q μ m d J y.hor g (k+1)).1.sup u') = img d J X ↔
      hul (d:=d) (J:=J) ((stB D b cst F q μ m d J y.hor g (k+1)).1.sup u) = projection d J X := by
    refine Iff.trans (Eq.congr_left (congrArg (fun S => hul (d:=d) (J:=J) S) (s2.trans ?_))) key.symm
    exact congrArg (fun i => @Finset.image _ _ i I.φ _) (Subsingleton.elim _ _)
  by_cases hh : hul (d:=d) (J:=J) ((stB D b cst F q μ m d J y.hor g (k+1)).1.sup u) =
      projection d J X
  · rw [if_pos hh,if_pos (s3.2 hh)]
    exact congrArg Complex.re (hU.val u u' huu _ _ (w5 _ w4.choose_spec _ hh) _)
  · rw [if_neg hh,if_neg fun e => hh (s3.1 e)]

/-- The input of topL_of from the Turn charts. -/
theorem energy_of {Cf : ℝ → ℝ} {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF}
    {t1 t3 t5 : Fix3 → Thr} (h1 : CstB6 Cf D cst t1) (h3 : ChT D b cst t3)
    (h5 : Turn D b cst t5) : ∃ t, Energy D b cst t := by
  obtain ⟨t,h⟩ := energy_at hD h1 h3 h5
  obtain ⟨Cv,_,h1⟩ := h1
  refine ⟨fun F => (t F).sup (t1 F),?_⟩
  intro F hF hτ q hq μ m k d J _ _ hor ed eJ hd hJ
  obtain ⟨C4,-,h1⟩ := h1 F hF hτ
  obtain ⟨⟨⟨ok,_,_⟩,_⟩,_⟩ := h1 q hq.right
  have hR : 1 ≤ q.R₀ := ((Real.one_le_exp (by positivity)).trans hq.right.r).trans hq.right.R.1
  exact h F hF hτ q hq.left μ m k (zeroAxis hor) 0 le_rfl zero_le_one
    (by rw [zero_cx]; simpa only [FH.R6.CN.cx_zero] using cx_zero_le ok hR k) d J ed eJ hd hJ

#print axioms flat
#print axioms free_support
#print axioms energy_at
#print axioms energy_of
end FH.CY.GT

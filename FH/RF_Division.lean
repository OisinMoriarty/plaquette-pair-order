import FH.RF_Frame

/-
A single 27-piece division with central box R, controlling fees by D² uniformly in the inward margin.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
open FH.HX.Sh hiding tmE

structure Inset (Q R : Box) (w : ℝ) : Prop where
  xlo : w ≤ (R.x1:ℝ) - Q.x1
  xhi : w ≤ (Q.x1:ℝ) + Q.L1 - (R.x1 + R.L1)
  ylo : w ≤ (R.x2:ℝ) - Q.x2
  yhi : w ≤ (Q.x2:ℝ) + Q.L2 - (R.x2 + R.L2)
  tlo : w ≤ R.t0 - Q.t0
  thi : w ≤ Q.t1 - R.t1

theorem Inset.weak {u : ℝ} (h : Inset Q R w) (hu : u ≤ w) : Inset Q R u :=
  ⟨hu.trans h.xlo,hu.trans h.xhi,hu.trans h.ylo,hu.trans h.yhi,hu.trans h.tlo,hu.trans h.thi⟩

def unitFee (τ : ℝ) := 4 * 27 * 1228800 + 36 * (16 + 4224 * τ)

structure Division (Q R : Box) (w D : ℝ) where
  V : Points → Box
  S : Set ℝ
  Cs : Finset Site
  dv : Dv grid V Q S
  mid : V center = R
  large : ∀ i ∈ grid, Large (V i) w
  limits : ∀ i ∈ grid, Limits (V i) D
  crosses : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites → Cr grid V t ev → ev ∈ evs Cs
  fee : ∀ c : Case, c.P.ε₀ ≤ 1 →
    cutFee c grid V Q Cs (4 * seamBase D) ≤ unitFee c.P.τ * D^2

theorem cost36 (h : Limits Q D) : cost Q inds.card inds.card inds.card ≤ 36*D^2 := by
  have hp := Q.hlen
  have hD : 0 ≤ D := by linarith [h.2.2]
  have l₁ := mul_le_mul h.2.1 h.2.2 hp.le (by positivity)
  have l₂ := mul_le_mul h.1 h.2.2 hp.le (by positivity)
  have l₃ := mul_le_mul h.1 h.2.1 (Nat.cast_nonneg _) (by positivity)
  norm_num [cost,inds,Tri]
  linarith

set_option maxHeartbeats 900000 in
theorem divide (hQ : Limits Q D) (h : Inset Q R w) (hl : Large R w) (hw : 1 ≤ w) :
    Nonempty (Division Q R w D) := by
  obtain ⟨x,a,h1,x₁,a₁,xa⟩ := trisectZ hw h.xlo hl.1 h.xhi
  obtain ⟨y,b,h2,y₁,b₁,yb⟩ := trisectZ hw h.ylo hl.2.1 h.yhi
  obtain ⟨t,l,S,h3,t₁,l₁,tl⟩ := trisectR hw h.tlo hl.2.2 h.thi
  let V := fun i : Points =>
    (⟨x i.1,y i.2.1,a i.1,b i.2.1,t i.2.2,l i.2.2,R.s,R.ph,
      zero_lt_one.trans_le (hw.trans (tl _).1)⟩ : Box)
  have v : IsP V inds inds inds x a y b t l := fun _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  refine ⟨⟨V,S,Csite inds inds x a y b Q,prod_dv h1 h2 h3 v,?_,?_,?_,
    Csite_ok h1 h2 h3 v,?_⟩⟩
  · dsimp only [V,center]
    simp only [x₁,a₁,y₁,b₁,t₁,l₁]
  · intro i _
    exact ⟨(xa i.1).1,(yb i.2.1).1,(tl i.2.2).1⟩
  · intro i _
    exact ⟨(Nat.cast_le.mpr (xa i.1).2).trans hQ.1,
      (Nat.cast_le.mpr (yb i.2.1).2).trans hQ.2.1,(tl i.2.2).2.trans hQ.2.2⟩
  intro C hs
  have hτ := C.P.hτ
  have n1 := bd_sum8 h1 h2 h3 v
  have n2 := ev_sum8 (Q:=Q) (J1:=inds) (J2:=inds) (J3:=inds) (lo1:=x) (l1:=a) (lo2:=y) (l2:=b)
  have n3 := wd_sum8 h1 h2 h3 v
  have m1 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hs).trans n1
  rw [show Q.t1-Q.t0 = Q.len from by unfold Box.t1;ring] at n2
  have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 8 * C.P.τ by positivity)
  have m4 := mul_le_mul_of_nonneg_left (cost36 hQ) (show 0 ≤ 16 + 4224*C.P.τ by positivity)
  unfold cutFee margin unitFee grid seamBase
  linarith only [m1,m2,m4,n3]

#print axioms divide
end FH.RiskF
end

/-
For an unoccupied interior box the open marked integrand is exactly the unmarked one. Closed time faces matter for the potential.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}

def Quiet (R : Box) (G : Graph) (Fl : List Flag) : Prop :=
  (∀ v, ¬ ((G.node v).site ∈ R.sites ∧ R.t0 ≤ (G.node v).time ∧ (G.node v).time ≤ R.t1)) ∧
    ∀ f ∈ Fl, ¬ R.deep f.x (16*f.r)

def Inner (c : Case) (b : Fin 3 → ℝ) (R : Box) (U : ℝ) : Prop :=
  ∀ lam E, Unrestr R lam → FH.U.ExtOk E R lam → upper (Zo c.P c.g b c.Φ E R lam) U

theorem marker_origin {p : Site × ℝ} (h : p ∈ G.marks) :
    ∃ v, p = ((G.node v).site,(G.node v).time) := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨v,_,e⟩ := List.mem_map.mp h
    exact ⟨v,e.symm⟩
  · obtain ⟨e,_,h⟩ := List.mem_flatMap.mp h
    rcases List.mem_cons.mp h with t|t
    · exact ⟨(G.edge e).tl,t⟩
    · exact ⟨(G.edge e).hd,List.mem_singleton.mp t⟩

theorem Quiet.reads (h : Quiet R G Fl) (hp : FH.U.PotOkM c.P.ε₀ c.Φ) :
    PhiOnM c.Φ R .open_ G.marks = PhiOnM c.Φ R .open_ [] := by
  classical
  funext l
  simp only [PhiOnM]
  apply tsum_congr
  intro S
  split_ifs with hi
  · apply hp.reads _ _ _ _ _ (fun _ _ => ⟨fun _ _ => rfl,rfl⟩)
    apply List.filter_eq_nil_iff.mpr
    intro p hm ht
    obtain ⟨v,rfl⟩ := marker_origin hm
    have t := hi _ (of_decide_eq_true ht)
    exact h.1 v ⟨t.1,t.2 ⟨Int.floor_le _,Int.lt_floor_add_one _⟩⟩
  · rfl

theorem Quiet.inner (h : Quiet R G Fl) (hp : FH.U.PotOkM c.P.ε₀ c.Φ)
    (hl : Unrestr R lam) (rk : RankRule) (b : Fin 3 → ℝ) :
    mass R (cash rk c .open_ R lam G [] (fixed c.P G b)) =
    Zo c.P c.g b c.Φ .open_ R lam := by
  classical
  have a : plain lam := fun _ h => (hl _ h).1
  have n : ∀ v, ¬(G.node v).In R := fun v t => h.1 v ⟨t.1,t.2.1.le,t.2.2.le⟩
  have f : ∀ e, ¬Full R G e := fun e t => n _ t.1
  have z : nodes R G = [] := by
    exact List.eq_nil_iff_forall_not_mem.mpr fun _ ha => by
      obtain ⟨v,t,_⟩ := node_in ha
      exact n v t
  have s : nSrc R G = 0 := by
    unfold nSrc
    exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr (fun v _ t => n v t.1))
  rw [fixed_mass rk c _ _ a]
  simp [Zw,ZG,edgeX,f,no_caps a,z,s,h.reads hp,Zo,ZoF,FH.er]

theorem Quiet.saved_empty {V : Points → Box} (h : Quiet R G Fl) (hm : V center = R)
    (P : Params) (D : ℝ) : saved P D V Fl center = [] := by
  classical
  apply List.filter_eq_nil_iff.mpr
  intro f hf hs
  exact h.2 f hf (hm ▸ (of_decide_eq_true hs).2)

#print axioms Quiet.inner
#print axioms Quiet.saved_empty
end FH.RiskF
end

/-
The exact marked frame cut. Only the interior is paid using the uniform unmarked upper estimate. The other 26 pieces use the two-scale rectangular estimate.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}

variable {U : ℝ}

theorem price_sum (p : Division Q R w D) (U x : ℝ) :
    (∑ i ∈ grid, if i = center then U else x * (p.V i).vol) =
      U + x*(Q.vol - R.vol) := by
  rw [← Finset.sum_erase_add _ _ center_mem,if_pos rfl]
  rw [Finset.sum_congr (rfl : grid.erase center = grid.erase center)
    (g:=fun i => x * (p.V i).vol)
    (fun i hi => if_neg (Finset.mem_erase.mp hi).1),← Finset.mul_sum]
  have e := p.dv.vol
  rw [← Finset.sum_erase_add _ _ center_mem,p.mid] at e
  rw [← e]; ring

theorem frame_cut (p : Division Q R w c.D)
    (h : Setup rk X Cs ps c Cb C₀ K w)
    (lim : 2 * minor X C₀ K * w^(X.σ/2) ≤ w^X.σ)
    (hw : (mesh 0:ℝ) ≤ w) (hs : w ≤ c.D)
    (ht : FHG.B10 X.X.P₀ w c.H b)
    (hg : Safe c G (fixed c.P G b) Q c.D) (hf : FlagsOk c.P c.r₀ c.D Q Fl)
    (hl : Unrestr Q lam) (he : FH.U.ExtOk E Q lam)
    (hq : Quiet R G Fl) (hu : Inner c b R U) :
    upper (Zw rk c.P c.g b c.Φ E Q lam G c.H Fl fun _ => 1)
      (U + dem X c.P Cb b w * (Q.vol - R.vol) + unitFee c.P.τ * c.D^2) := by
  classical
  have hD := (mesh_one 0).trans (hw.trans hs)
  have hp := zero_lt_one.trans_le hD
  have hret := retain27 p.dv grid_count h.paper.hk hD p.limits hf h.r0 h.paper.hδ
  let x := fun i : Points => if i = center then U else dem X c.P Cb b w * (p.V i).vol
  have sub : ∀ i ∈ grid, ∀ r, Unrestr (p.V i) r →
      mass (p.V i) (cash rk c .open_ (p.V i) r G (saved c.P c.D p.V Fl i) (fixed c.P G b)) ≤
        er (Real.exp (x i)) := by
    intro i hi r hr
    unfold x
    split_ifs with m
    · subst i
      rw [p.mid] at hr
      rw [p.mid,hq.saved_empty p.mid,hq.inner h.prior.c11 hr]
      exact FH.K.up_iff.mp (hu _ .open_ hr trivial)
    · exact sheet_cash h lim hw hs (p.large _ hi) ht G
        (hg.child hp le_rfl h.paper.hδ (p.dv.sub _ hi)) _
        (saved_ok hf le_rfl hp h.paper.hδ _ _) r .open_ hr trivial
  have m := cut h.hm p.dv h.prior.c11 he hl (fixed_add _ _ _) (fixed_meas _ _ _)
    hg.edge hret hg.mv p.crosses (U:=fun i => er (Real.exp (x i))) sub
  rw [fixed_mass rk c E Q (show plain lam from fun a ha => (hl _ ha).1),
      ← ex_sum,er_exp] at m
  refine FH.K.up_iff.mpr (m.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)))
  unfold x
  rw [price_sum p]
  linarith only [p.fee c h.prior.c11.small]

#print axioms frame_cut
end FH.RiskF
end

/-
Apply the marked pressure with w=D/2. This bounds every possible response coefficient in the test, including the range with no prior sides.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}

def surf (X : FHG.Fix3) (Cb : ℝ) :=
  512 * max X.X.C₁ Cb + 4 * mainFee X.σ * (1 + X.X.C₂)

theorem cube {D : ℝ} (h : Q.IsCube) (hq : Q.s = D) (hd : 1024 ≤ D) :
    Large Q (D/2) ∧ Q.vol ≤ D^3 + 512*D^2 ∧ Q.vol ≤ 2*D^3 := by
  obtain ⟨_,he,hw,hl⟩ := h
  rw [hq] at hw hl
  norm_num [b₀, abs_le] at hw
  have hs : Large Q (D/2) := by
    unfold Large; rw [← he,hl]; exact ⟨by linarith, by linarith,by linarith⟩
  have hv : Q.vol ≤ D^3 + 512*D^2 := by
    have a : (Q.L1:ℝ)^2 ≤ (D+128)^2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
    have b : (Q.L1:ℝ)^2 ≤ D^2 + 512*D := by linarith
    unfold Box.vol; rw [← he,hl]
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ D by linarith)]
  refine ⟨hs,hv,hv.trans ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hd (sq_nonneg D),sq_nonneg D]

theorem dens_whole {D : ℝ} (h : Q.IsCube) (hq : Q.s = D) (hd : 1024 ≤ D)
    (hx : X.Ok) (hb : n3 b ≤ 1) (P : Params) (Cb : ℝ) :
    dem X P Cb b (D/2) * Q.vol ≤
      P.p*Q.vol + max X.X.C₁ Cb * n3 b^2 * D^3 + surf X Cb * D^(2+X.σ) := by
  obtain ⟨_,hv,hw⟩ := cube h hq hd
  have p : 0 < D := by linarith
  have hσ : 0 < X.σ := hx.x.g11.1
  have b₀ : 0 < max X.X.C₁ Cb := hx.x.pos.2.2.2.1.trans_le (le_max_left _ _)
  have z : n3 b ^ 2 ≤ 1 := by
    have hn : 0 ≤ n3 b := Real.sqrt_nonneg _
    nlinarith
  have q₁ := mul_le_mul_of_nonneg_left hv (show 0 ≤ max X.X.C₁ Cb * n3 b^2 by positivity)
  have q₂ := mul_le_mul_of_nonneg_left (z.trans
    (Real.one_le_rpow (by linarith : 1 ≤ D) hσ.le))
    (show 0 ≤ max X.X.C₁ Cb * D^2 by positivity)
  have q₃ : ((D/2)^X.σ / (D/2)) * Q.vol ≤ 4 * D^2 * D^X.σ := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < D/2)]
    have t := mul_le_mul (Real.rpow_le_rpow (by positivity : 0 ≤ D/2)
      (by linarith : D/2 ≤ D) hσ.le) hw (volume_nn _) (by positivity)
    linarith
  have q₄ := mul_le_mul_of_nonneg_left q₃
    (mul_nonneg (fee_pos hσ).le (by linarith [hx.x.pos.2.2.2.2.1] : 0 ≤ 1+X.X.C₂))
  rw [Real.rpow_add p,Real.rpow_two]
  unfold dem surf
  linarith only [q₁,q₂,q₄]

theorem in_window (hX : X.Ok) (hw : Window rk X Cs ps Cb C₀ K)
    (hp : FH.U.SPrior rk (XF X Cs ps) c) (df : 256 ≤ c.Df)
    (hr : Range c) (h9 : B9 c.P c.D c.H c.Hact)
    (hw1 : 1 ≤ w) (hw2 : w ≤ (1-X.X.cgap)*c.D) (hw3 : w ≤ c.D) :
    Setup rk X Cs ps c Cb C₀ K w :=
  hw c hp df w hw1 hw2 ((price_at hp hr h9).down hX (zero_lt_one.trans_le hw1) hw3)

theorem whole (hX : X.Ok) (win : Window rk X Cs ps Cb C₀ K)
    (hp : FH.U.SPrior rk (XF X Cs ps) c) (df : 256 ≤ c.Df)
    (hr : Range c) (h9 : B9 c.P c.D c.H c.Hact)
    {W : Wit} (hw : FH.U.WitOk rk W c 1) (ha : W.adm = false)
    (hev : ∀ fl, W.ev fl = 1) (hb : B10 c.P c.D c.H W.b)
    (hD : 1024 ≤ c.D) (hu : (mesh 0:ℝ) ≤ c.D/2)
    (lim : 2 * minor X C₀ K * (c.D/2)^(X.σ/2) ≤ (c.D/2)^X.σ) :
    upper (W.mass rk c fun _ => 1)
      (c.P.p*W.Q.vol + max X.X.C₁ Cb * n3 W.b^2 * c.D^3 + surf X Cb * c.D^(2+X.σ)) := by
  have hgap : X.X.cgap ≤ 1/4 := hX.x.gap.2.trans (min_le_right _ _)
  have h := in_window hX win hp df hr h9 ((mesh_one 0).trans hu)
    (by nlinarith) (by linarith)
  have tilt := field_at hp hb
  have hw' : Unrestr W.Q W.wall := by simpa [ha] using hw.wall
  have hb' : n3 W.b ≤ 1 := tilt_unit hX (by linarith) tilt
  have hq := (cube hw.cube.1 hw.cube.2 hD).1
  have ht := sheet_cash h lim hu (by linarith : c.D/2 ≤ c.D) hq
    (tilt_down hX (by linarith) (by linarith) tilt) W.G
  have m := ht (h.safe (by linarith) hw.graph hb' hw.ch) W.Fl hw.flags
    W.wall W.ext hw' hw.ext
  rw [fixed_mass rk c W.ext W.Q (show plain W.wall from fun a ha => (hw' a ha).1)] at m
  unfold Wit.mass
  simp_rw [hev,one_mul]
  exact FH.K.up_iff.mpr (m.trans (ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (dens_whole hw.cube.1 hw.cube.2 hD hX hb' c.P Cb))))

#print axioms whole
end FH.RiskF
end

/-
Common interior cube of side D−64w. Rounding is in the phase chosen by the cube and loses at most 128 per spatial width.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}

structure Nucleus (Q R : Box) (D w : ℝ) : Prop where
  parent : Q.IsCube
  side : Q.s = D
  width : 1024 ≤ w
  small : 256*w ≤ D
  box : R.IsCube
  len : R.s = D - 64*w
  margin : Inset Q R (30*w)

theorem place (hQ : Q.IsCube) (hs : Q.s = D) (hw : 1024 ≤ w) (hl : 256*w ≤ D) :
    ∃ R, Nucleus Q R D w := by
  have ht : 0 < D-64*w := by linarith
  let z : ℤ := ⌊32*w⌋
  let l := Lof (D-64*w)
  let R : Box := ⟨Q.x1+z,Q.x2+z,l,l,Q.t0+32*w,D-64*w,D-64*w,
    ⟨(Q.x1+z,Q.x2+z),false,false,false⟩,ht⟩
  have lp : |(l:ℝ) - (D-64*w)| ≤ 128 := FH.Lof_near ht.le
  have hd : b₀ ∣ l := dvd_mul_right _ _
  have hr : R.IsCube := ⟨⟨by simp [R],by simp [R],hd,hd⟩,rfl,by norm_num [R,b₀];exact lp,rfl⟩
  refine ⟨R,hQ,hs,hw,hl,hr,rfl,?_⟩
  obtain ⟨_,he,hv,ht⟩ := hQ
  rw [hs] at hv ht
  norm_num [b₀,abs_le] at hv lp
  have z₁ : (z:ℝ) ≤ 32*w := Int.floor_le _
  have z₂ : 32*w < (z:ℝ)+1 := Int.lt_floor_add_one _
  constructor <;> simp only [R,Int.cast_add,Box.t1,← he] <;> linarith

namespace Nucleus

variable (h : Nucleus Q R D w)
include h

theorem parent_size : Limits Q D := by
  obtain ⟨_,he,hq,hl⟩ := h.parent
  rw [h.side] at hq hl
  norm_num [b₀,abs_le] at hq
  unfold Limits; rw [← he,hl]
  exact ⟨by linarith [h.width,h.small],by linarith [h.width,h.small],by linarith [h.width,h.small]⟩

theorem inner_size : Large R w := by
  obtain ⟨_,he,hq,hl⟩ := h.box
  rw [h.len] at hq hl
  norm_num [b₀,abs_le] at hq
  unfold Large; rw [← he,hl]
  exact ⟨by linarith [h.width,h.small],by linarith [h.width,h.small],by linarith [h.width,h.small]⟩

theorem cut : Nonempty (Division Q R w D) :=
  divide h.parent_size (h.margin.weak (by linarith [h.width])) h.inner_size (by linarith [h.width])

theorem volume : Q.vol - R.vol ≤ 1024*w*D^2 := by
  obtain ⟨_,he,hq,hl⟩ := h.parent
  obtain ⟨_,he',hq',hl'⟩ := h.box
  rw [h.side] at hq hl
  rw [h.len] at hq' hl'
  norm_num [b₀,abs_le] at hq hq'
  have pw : 0 ≤ w := by linarith [h.width]
  have pd : 0 ≤ D := by linarith [h.small]
  have hu : (Q.L1:ℝ) - R.L1 ≤ 65*w := by linarith [h.width]
  have h₁ := mul_le_mul_of_nonneg_right hu (show 0 ≤ ((Q.L1:ℝ)+R.L1)*D by positivity)
  have h₂ := mul_le_mul_of_nonneg_left (by linarith [h.width] : (Q.L1:ℝ)+R.L1 ≤ 4*D)
    (show 0 ≤ 65*w*D by positivity)
  have h₃ := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg R.L1) (show (R.L1:ℝ) ≤ 2*D by linarith [h.width]) 2)
    (show 0 ≤ 64*w by positivity)
  unfold Box.vol
  rw [← he,← he',hl,hl']
  linarith only [h₁,h₂,h₃,show 0 ≤ w*D^2 by positivity]

end Nucleus
#print axioms place
#print axioms Nucleus.volume
#print axioms Nucleus.cut
end FH.RiskF
end

/-
Round the frame price to the exact units of R3_F20, with absolute choices A=64 and Af=1024 and a positive function only of σ.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {U e : ℝ}

def fee (σ : ℝ) := if 0 < σ then 1024*mainFee σ else 1

theorem fee_all (σ : ℝ) : 0 < fee σ := by
  unfold fee; split_ifs with h
  · have := fee_pos h; positivity
  · exact one_pos

def bill (X : FHG.Fix3) (P : Params) (b : Fin 3 → ℝ) (D : ℝ) (Q R : Box) (Cb e U : ℝ) :=
  U + P.p * (Q.vol - R.vol) + 1024 * X.X.d * max X.X.C₁ Cb * n3 b ^ 2 * D ^ 3 +
    (fee X.σ * (1 + X.X.C₂) * X.X.d ^ X.σ + e) * D ^ (2 + X.σ)

theorem base_cost (h : X.Ok) (hD : 0 ≤ D) (he : 0 ≤ e) :
    U + c.P.p * (Q.vol - R.vol) ≤ bill X c.P b D Q R Cb e U := by
  have h₁ : 0 < max X.X.C₁ Cb := h.x.pos.2.2.2.1.trans_le (le_max_left _ _)
  have h₂ : 0 < 1 + X.X.C₂ := by linarith [h.x.pos.2.2.2.2.1]
  have hd := h.x.dd.1
  have hs := fee_all X.σ
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

theorem frame_cost (h : Nucleus Q R D (X.X.d*D)) (hx : X.Ok)
    (P : Params) (b : Fin 3 → ℝ) (Cb U : ℝ) :
    U + dem X P Cb b (X.X.d*D) * (Q.vol-R.vol) ≤ bill X P b D Q R Cb 0 U := by
  have pd := hx.x.dd.1
  have pD : 0 < D := by linarith [h.small,h.width]
  have hσ : 0 < X.σ := hx.x.g11.1
  have hb : 0 < max X.X.C₁ Cb := hx.x.pos.2.2.2.1.trans_le (le_max_left _ _)
  have hc : 0 < 1 + X.X.C₂ := by linarith [hx.x.pos.2.2.2.2.1]
  have hs := fee_pos hσ
  have a₁ := mul_le_mul_of_nonneg_left h.volume
    (show 0 ≤ max X.X.C₁ Cb * n3 b^2 by positivity)
  have a₂ := mul_le_mul_of_nonneg_left h.volume
    (show 0 ≤ mainFee X.σ * (1 + X.X.C₂) * ((X.X.d*D)^X.σ / (X.X.d*D)) by positivity)
  have q : mainFee X.σ * (1 + X.X.C₂) * ((X.X.d*D)^X.σ / (X.X.d*D)) *
      (1024*(X.X.d*D)*D^2) =
      fee X.σ * (1 + X.X.C₂) * X.X.d^X.σ * D^(2+X.σ) := by
    rw [Real.mul_rpow pd.le pD.le,Real.rpow_add pD,Real.rpow_two,fee,if_pos hσ]
    field_simp
  rw [q] at a₂
  unfold dem bill
  linarith only [a₁,a₂]

theorem paid_frame (p : Nucleus Q R c.D (X.X.d*c.D))
    (h : Setup rk X Cs ps c Cb C₀ K (X.X.d*c.D))
    (lim : 2 * minor X C₀ K * (X.X.d*c.D)^(X.σ/2) ≤ (X.X.d*c.D)^X.σ)
    (hu : (mesh 0:ℝ) ≤ X.X.d*c.D) (ht : FHG.B10 X.X.P₀ c.D c.H b)
    (hg : Safe c G (fixed c.P G b) Q c.D) (hf : FlagsOk c.P c.r₀ c.D Q Fl)
    (hl : Unrestr Q lam) (he : FH.U.ExtOk E Q lam)
    (hq : Quiet R G Fl) (hU : Inner c b R U) :
    upper (Zw rk c.P c.g b c.Φ E Q lam G c.H Fl fun _ => 1)
      (bill X c.P b c.D Q R Cb 0 U + unitFee X.X.P₀.τ * c.D^2) := by
  have hp := zero_lt_one.trans_le ((mesh_one 0).trans hu)
  have hs : X.X.d*c.D ≤ c.D := by linarith [p.small]
  obtain ⟨M⟩ := p.cut
  have q := frame_cut M h lim hu hs (tilt_down h.ok hp hs ht) hg hf hl he hq hU
  rw [h.same.1] at q
  exact q.trans (EReal.coe_le_coe_iff.mpr (add_le_add_right (frame_cost p h.ok c.P b Cb U) _))

#print axioms paid_frame
#print axioms base_cost
end FH.RiskF
end

/-
No isolated vertices. In the absence of full edges a cube sufficiently far from the parent boundary cannot meet any node, even at its closed time faces.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open FH.BR
variable {X : FHG.Fix3} {Cs ps u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}

def Here (R : Box) (v : Node) :=
  v.site ∈ R.sites ∧ R.t0 ≤ v.time ∧ v.time ≤ R.t1

structure Close (a v : Node) : Prop where
  x : |a.site.1-v.site.1| ≤ 1
  y : |a.site.2-v.site.2| ≤ 1
  t : |a.time-v.time| ≤ 8

theorem Close.symm {a v : Node} (h : Close a v) : Close v a := by
  constructor
  · rw [abs_sub_comm]; exact h.x
  · rw [abs_sub_comm]; exact h.y
  · rw [abs_sub_comm]; exact h.t

theorem incident (hG : FH.GraphOk Q G) (e : Fin G.E) :
    Close (G.node (G.edge e).hd) (G.node (G.edge e).tl) := by
  obtain ⟨e1, e2, e3, e4⟩ := hG.ends e
  have hη : (η : ℝ) = 1 / 200 := rfl
  rw [hη] at e3 e4
  have e3 := abs_le.1 e3; have e4 := abs_le.1 e4
  have loc : |(G.node (G.edge e).hd).site.1 - (G.node (G.edge e).tl).site.1| ≤ 1 ∧ |(G.node (G.edge e).hd).site.2 - (G.node (G.edge e).tl).site.2| ≤ 1 ∧
      |(G.edge e).hd₀.2 - (G.edge e).tl₀.2| ≤ 1 := by
    rw [e1, e2]
    rcases hG.kind e with ⟨h1, h2, -⟩ | ⟨h1, j, h2⟩ | ⟨h1, h2⟩
    · refine ⟨?_, ?_, by rw [h2]; simp⟩ <;> unfold adjacent at h1 <;> simp only [abs_le] <;> omega
    · refine ⟨by rw [h1]; simp, by rw [h1]; simp, ?_⟩
      rcases h2 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> simp
    · refine ⟨by rw [h1]; simp, by rw [h1]; simp, ?_⟩
      have f := fun x : ℝ => And.intro (Int.floor_le x) (And.intro (Int.lt_floor_add_one x) (And.intro (Int.le_ceil x) (Int.ceil_lt_add_one x)))
      obtain ⟨a1, a2, a3, a4⟩ := f (G.edge e).hd₀.2
      obtain ⟨b1, b2, b3, b4⟩ := f (G.edge e).tl₀.2
      rcases h2 with (h2 | h2) | (h2 | h2) <;> rw [abs_le] <;> constructor <;> linarith
  obtain ⟨l1, l2, l3⟩ := loc
  have l3 := abs_le.1 l3

  exact ⟨l1,l2,by rw [abs_le]; constructor <;> linarith⟩

theorem Inset.neighbor {a v : Node} (h : Inset Q R 9) (hv : Here R v)
    (ha : Close a v) : a.In Q := by
  obtain ⟨xl,xh,yl,yh,tl,th⟩ := h
  obtain ⟨h₁,h₂,h₃⟩ := hv
  obtain ⟨x,y,t⟩ := ha
  rw [mem_s] at h₁
  have h₄ : Q.x1 + 1 ≤ R.x1 := by exact_mod_cast (by linarith : (Q.x1:ℝ)+1 ≤ R.x1)
  have h₅ : R.x1 + R.L1 + 1 ≤ Q.x1 + Q.L1 := by
    exact_mod_cast (by linarith : (R.x1:ℝ) + R.L1 + 1 ≤ Q.x1 + Q.L1)
  have h₆ : Q.x2 + 1 ≤ R.x2 := by exact_mod_cast (by linarith : (Q.x2:ℝ)+1 ≤ R.x2)
  have h₇ : R.x2 + R.L2 + 1 ≤ Q.x2 + Q.L2 := by
    exact_mod_cast (by linarith : (R.x2:ℝ) + R.L2 + 1 ≤ Q.x2 + Q.L2)
  rw [abs_le] at x y t
  exact ⟨mem_s.mpr (by omega),by linarith,by linarith⟩

theorem Inset.incident (h : Inset Q R 9) (hg : FH.U.GraphOk Q G)
    (v : Fin G.N) (hv : Here R (G.node v)) :
    ∃ e, Full Q G e ∧ ((G.edge e).tl = v ∨ (G.edge e).hd = v) := by
  have hi := h.neighbor hv (show Close (G.node v) (G.node v) by constructor <;> simp)
  obtain ⟨e,hv'⟩ := hg.noiso v
  have hc := FH.RiskF.incident hg.toGraphOk e
  refine ⟨e,?_,hv'⟩
  rcases hv' with rfl|rfl
  · exact ⟨hi,h.neighbor hv hc⟩
  · exact ⟨h.neighbor hv hc.symm,hi⟩

theorem bare_quiet (h : Inset Q R 9) (hg : FH.U.GraphOk Q G)
    (hn : ¬∃ e, Full Q G e) : Quiet R G [] := by
  refine ⟨fun v hv => ?_,by simp⟩
  obtain ⟨e,he,_⟩ := h.incident hg v hv
  exact hn ⟨e,he⟩

#print axioms bare_quiet
end FH.RiskF
end

import FH.RF_Mean

/-
Separate a chosen flag into its premium and the exact extra-test observable. This uses its original phase law even for the first exit.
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
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
theorem separate_flag (a : FlagsOk c.P c.r₀ c.D Q Fl) (w : 1024 ≤ c.r₀) (m : F ∈ Fl) :
    ∃ Fa : List Flag, Fa.Sublist Fl ∧ (F::Fa).Perm Fl ∧ Sparse F.x Fa := by
  let Fa := Fl.erase F
  have p : (F::Fa).Perm Fl := (List.perm_cons_erase m).symm
  have y := a.disj.perm p.symm (fun {_ _} h => Disjoint.symm h)
  have j := (List.pairwise_cons.1 y).1
  refine ⟨Fa,List.erase_sublist,p,?_⟩
  intro g h i
  exact Set.disjoint_left.1 (j g h) (center_mem3 _ (by linarith [(a.scale _ m).1])) i

def gain (F : Flag) := F.rho * F.r ^ (3/2:ℝ)
theorem pay_unit (h : 1024 ≤ F.r) (hr : F.rho ≤ 2) :
    expE (gain F) * rebateAt F.r ≤ 1 := by
  have u : 0 < F.r := by linarith
  have k : 4*F.r^(3/2:ℝ) ≤ F.r^2 := by
    have t : 4 ≤ F.r^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) u.le).mpr (by linarith)
    refine (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ F.r^(3/2:ℝ))).trans_eq ?_
    rw [← Real.rpow_add u,show (1/2:ℝ)+3/2 = 2 by norm_num,Real.rpow_two]
  rw [rebateAt,← expE_add]
  refine le_trans (expE_le (y:=0) ?_) (by simp [expE])
  unfold gain
  linarith only [k,mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ F.r^(3/2:ℝ))]

theorem gain_at (m : (F::Fa).Perm Fl) (ℓ : List Ev) :
    density rk c b Q lam G Fl o none ℓ =
      expE (gain F) * density rk c b Q lam G Fa o (some F) ℓ := by
  let T := fixed c.P G b
  have w : premium Fl = gain F + premium Fa := (m.map _).sum_eq.symm
  have e : energy c .open_ Q lam G Fl T ℓ = gain F + energy c .open_ Q lam G Fa T ℓ := by
    unfold energy;rw [w];ring
  have k : odds rk c.P c.H Fl Q lam G ℓ = chance rk c.P c.H F Q lam G ℓ *
      odds rk c.P c.H Fa Q lam G ℓ := (m.map _).prod_eq.symm
  simp only [density,test,cash]
  split_ifs
  · dsimp [T] at e
    rw [e,k]
    simp only [expE,Real.exp_add,er,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_one]
    ac_rfl
  simp
#print axioms separate_flag
#print axioms pay_unit
#print axioms gain_at
end FH.RiskF
end

/-
The clearing induction. All old phases, flags, charges and admitted trial lists are kept wherever the earlier estimates require them.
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
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
variable {n : ℕ}
namespace Scope
variable (h : Scope rk X Cs ps c W A R s t)
include h
theorem remove_flag (a : Current c W A s G Fl) (z : Below rk c W A s t n)
    (b : level W.Q G Fl ≤ n+1) (m : F ∈ Fl) (i : A.deep F.x (X.X.d*s)) :
    tally rk c W.b W.Q W.wall G Fl (some A) none ≤ expE t := by
  have y := a.flags.scale F m
  have q := h.large.trans y.1
  have g := a.clean F m ⟨F.x,i (center_mem3 _ (by linarith [h.low])),
    center_mem3 _ (by linarith)⟩
  obtain ⟨Fa,l,p,sp⟩ := separate_flag a.flags h.large m
  have k : level W.Q G Fa ≤ n := by
    unfold level at b ⊢
    have w := p.length_eq
    rw [List.length_cons] at w
    omega
  have u := h.ladder (a.sub l) z i sp (Or.inl k)
    (F:=F) ⟨rfl,a.flags.law F m,by linarith [h.funds.floor_le,h.funds.cheap,h.funds.prior.par.1],g.1⟩
  have w := density_borel h.tools.borel h.plain_ h.funds.prior.c11 h.gate_visit
    G W.Q Fa (some F) W.b
  have eq : density rk c W.b W.Q W.wall G Fl (some A) none =
      fun ℓ => expE (gain F) * density rk c W.b W.Q W.wall G Fa (some A) (some F) ℓ :=
    funext (gain_at p)
  rw [tally,eq,mass_mul W.Q _ w]
  refine (mul_le_mul_left' u (expE (gain F))).trans ?_
  rw [← mul_assoc]
  have r := pay_unit q (by linarith [(a.flags.coef F m).2,
    Real.rpow_le_one_of_one_le_of_nonpos h.funds.D (neg_nonpos.mpr h.funds.δ)])
  exact (mul_le_mul' r le_rfl).trans_eq (one_mul _)

theorem clear_all (n : ℕ) : Below rk c W A s t n := by
  induction n with
  | zero =>
    intro G Fl a b
    unfold level at b
    have k : Fl = [] := List.length_eq_zero_iff.mp (by omega)
    subst Fl
    refine h.quiet a (bare_quiet (h.desk.trans h.where_.frame (by norm_num)) a.graph ?_)
    rintro ⟨j,m⟩
    have q : 0 < nFull W.Q G := Finset.card_pos.mpr ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,m⟩⟩
    omega
  | succ n ih =>
    intro G Fl a b
    by_cases q : ∃ F ∈ Fl, A.deep F.x (X.X.d*s)
    · obtain ⟨F,m,d⟩ := q
      exact h.remove_flag a ih b m d
    push_neg at q
    by_cases u : ∃ i, Here R (G.node i)
    · obtain ⟨i,j⟩ := u
      exact h.remove_edge a ih b q i j
    push_neg at u
    refine h.quiet a ⟨u,?_⟩
    intro F m i
    have l := h.large.trans (a.flags.scale F m).1
    exact q F m (h.deep_core (i (center_mem3 _ (by linarith))))

#print axioms clear_all
end Scope
end FH.RiskF
end

/-
Only the boundary of the parent pays for replacing its original marked exterior by the open exterior, including at nonintegral time faces.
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
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
open FH.HX.Sh hiding tmE
variable {ℓ : List Ev}
theorem one_div (Q) : Dv ({()} : Finset Unit) (fun _ => Q) Q ∅ :=
  ⟨fun _ _ => ⟨Finset.Subset.refl _,le_rfl,le_rfl⟩,
    fun x h t p q _ => ⟨(),Finset.mem_singleton_self _,h,p,q⟩,
    fun _ _ _ _ _ _ _ _ _ _ => Subsingleton.elim _ _,by simp,Set.finite_empty⟩

theorem unseal_parent (h : FH.U.PotOkM c.P.ε₀ c.Φ) (he : FH.U.ExtOk E Q lam)
    (w : Valid Q lam G ℓ) (l : Unrestr Q lam)
    (t : ∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1)
    (z : Q.IsCube) (s : Q.s = c.D) (hD : 1024 ≤ c.D) :
    pot c.Φ E Q lam G ℓ ≤ 96*c.D^2 + pot c.Φ .open_ Q lam G ℓ := by
  have ex : FHGR.U.ExtOk (FH.T.sX E) Q lam := by cases E <;> exact he
  obtain ⟨v,hr,hv⟩ := w.2
  obtain ⟨a,b⟩ := ext_agree ex (chron_so _) (w.inside l t) hr hv
  have eq := phi_marked G.marks (one_div Q) (ε₀:=c.P.ε₀) (Φ:=c.Φ)
    (h':=fun _ => ⟨lam.wlo,events lam Q G ℓ⟩)
    ⟨FH.T.potOk_iff.2 h.toPotOkM,h.empty,h.conn⟩
    (fun _ _ _ _ _ _ => ⟨fun _ _ => rfl,rfl⟩) a b
  simp only [← FH.T.phi_eq,FH.T.tX_sX,Finset.sum_singleton,show FH.T.tX .open_ = .open_ from rfl] at eq
  have e₀ : c.P.ε₀ ≤ 1 := h.small
  have m := mul_le_mul_of_nonneg_left e₀ (Nat.cast_nonneg (α:=ℝ) (bdC Q).card)
  unfold pot
  linarith only [m,square_fee z s hD,(abs_le.1 eq).2]
#print axioms unseal_parent
end FH.RiskF
end

/-
Open the exterior once and omit the initial seam flags for a single quadratic price.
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
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
open FH.HX.Sh hiding tmE
variable {ℓ : List Ev}

def original (rk : RankRule) (c : Case) (W : Wit) :=
  cash rk c W.ext W.Q W.wall W.G W.Fl (fixed c.P W.G W.b)
def opening (P : Params) := shield P + 96

theorem mass_time {Y Z : Pay} (h : ∀ ℓ, (∀ y ∈ ℓ, Q.t0 < y.1 ∧ y.1 < Q.t1) → Y ℓ ≤ Z ℓ) :
    mass Q Y ≤ mass Q Z := by
  rw [mass_eq,mass_eq]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e => ?_
  refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas Q.t0 Q.t1 n)).2 ?_)
  exact Eventually.of_forall fun ts d => h _ (lst_forall.2 d.2)

theorem open_pay (h : FH.U.PotOkM c.P.ε₀ c.Φ) (w : FH.U.WitOk rk W c 1)
    (l : Unrestr W.Q W.wall) (hD : 1024 ≤ c.D)
    (q : Omit W.Fl Fa (shield X.X.P₀*c.D^2))
    (ht : ∀ y ∈ ℓ, W.Q.t0 < y.1 ∧ y.1 < W.Q.t1) :
    original rk c W ℓ * gate rk c W.Q W.wall W.G (some A) ℓ ≤
      expE (opening X.X.P₀*c.D^2) * density rk c W.b W.Q W.wall W.G Fa (some A) none ℓ := by
  unfold original density
  rw [test,mul_one,cash,cash]
  by_cases j : Valid W.Q W.wall W.G ℓ
  swap
  · rw [if_neg j,zero_mul];exact zero_le _
  rw [if_pos j,if_pos j]
  have o := unseal_parent h w.ext j l ht w.cube.1 w.cube.2 hD
  have i := q.1 (fun F => chance rk c.P c.H F W.Q W.wall W.G ℓ)
    (fun F => chance_le rk c.P c.H F W.Q W.wall W.G ℓ)
  have e : energy c W.ext W.Q W.wall W.G W.Fl (fixed c.P W.G W.b) ℓ ≤
      opening X.X.P₀*c.D^2 + energy c .open_ W.Q W.wall W.G Fa (fixed c.P W.G W.b) ℓ := by
    unfold energy opening
    linarith only [o,q.2]
  refine (mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (expE_le e)) i) le_rfl).trans_eq ?_
  rw [expE_add]
  unfold expE odds er
  ac_rfl

#print axioms open_pay
#print axioms mass_time
end FH.RiskF
end

/-
An upper bound for every single outer placement avoiding the finitely many upper time ties.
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
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
namespace Scope
variable (h : Scope rk X Cs ps c W A R s t)
include h

theorem entered (w : FH.U.WitOk rk W c 1) (v : ∀ i,(W.G.node i).time ≠ A.t1) :
    mass W.Q (fun ℓ => original rk c W ℓ * gate rk c W.Q W.wall W.G (some A) ℓ) ≤
      expE (opening X.X.P₀*c.D^2) * expE t := by
  have a := h.where_.one
  have d := a.trans h.where_.high
  have y : ∀ F ∈ W.Fl, Near A F → F.r ≤ s := by
    intro F m _
    refine (w.flags.scale F m).2.trans ?_
    rw [div_le_iff₀ (show (0:ℝ) < c.P.K by linarith [h.funds.K₀])]
    linarith only [h.where_.mid,a,
      mul_le_mul_of_nonneg_left h.funds.K₀ (show 0 ≤ s by linarith)]
  have z := burn_paid w.flags h.funds h.where_.cube h.where_.side a y
  have k := pow_le_pow_left₀ (show 0 ≤ s by linarith) h.where_.high 2
  have m := cool_omit (z.trans (mul_le_mul_of_nonneg_left k (shield_nn _)))
  let Fa := cool c.P A s W.Fl
  have q : Current c W A s W.G Fa :=
    ⟨w.graph,w.ch,h.where_.pad.wall h.wall v,subflags w.flags List.filter_sublist,
      cool_clean _ _ _ _⟩
  have i := h.clear_all _ W.G Fa q le_rfl
  have p := density_borel h.tools.borel h.plain_ h.funds.prior.c11 h.gate_visit
    W.G W.Q Fa none W.b
  refine le_trans ?_ (mul_le_mul_left' i _)
  rw [tally,← mass_mul W.Q _ p]
  exact mass_time (fun _ ht => open_pay h.funds.prior.c11 w h.wall d m ht)

#print axioms entered
end Scope

variable {ρ : RCand}
theorem at_phase (k : Tools rk) (r : Reserve rk X Cs ps c W.b (shield X.X.P₀))
    (p : Nucleus W.Q R c.D (X.X.d*c.D)) (a : s = (1-8*X.X.d)*c.D)
    (l : 3/2*c.Df ≤ s) (g : Cap rk c W R t) (w : FH.U.WitOk rk W c 1)
    (wall : Unrestr W.Q W.wall) (side : ρ.u = s) (h : ρ.Ok c.P c.D X.X.d X.X.d W.Q)
    (ph : Phase) (hp : ρ.law ph ≠ 0) :
    mass W.Q (fun ℓ => original rk c W ℓ *
      prevalence rk c W.Q W.wall W.G ρ.κ ph ρ.x ρ.u ℓ) ≤
      expE (opening X.X.P₀*c.D^2) * expE t := by
  obtain ⟨_,_,_,d,m,i⟩ := h
  have j : plain W.wall := fun _ y => (wall _ y).1
  have b : Borel (original rk c W) :=
    cash_borel k.borel r.prior.c11 W.ext W.Q j W.G W.Fl (fixed_meas _ _ _)
  have u : 1024 ≤ ρ.u := by linarith [r.start,r.floor_le]
  refine average k.borel j b (mul_pos (r.ok.x.dd.1.trans_le d) (by linarith)) ?_
  intro v z y
  have M := (margin_iff (show 0 ≤ X.X.d*c.D by linarith [p.width])).2 (i ph v hp z)
  have w₀ := panel_of p a ⟨ph,ρ.x,ρ.u,v,rfl⟩ (candidate_box ph ρ.x z u m) side M
  exact Scope.entered ⟨k,r,wall,w₀,l,g⟩ w y
#print axioms at_phase
end FH.RiskF
end

/-
The joint admission mass is a sum of the exact list integrals over arbitrary phase laws.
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
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
variable {ρ : RCand}
def hitPay (rk : RankRule) (c : Case) (W : Wit) (ρ : RCand) (fl : FreeList) :=
  ρ.avg (fun P => if Admitted c.P c.H P (candRec rk (W.h fl) P) then 1 else 0)
def pick (rk : RankRule) (c : Case) (W : Wit) (ρ : RCand) (ph : Phase) : Pay :=
  fun ℓ => original rk c W ℓ * prevalence rk c W.Q W.wall W.G ρ.κ ph ρ.x ρ.u ℓ

theorem phase_mass (k : Tools rk) (pot : FH.U.PotOkM c.P.ε₀ c.Φ)
    (j : plain W.wall) (e : ∀ fl, W.ev fl = 1) :
    W.mass rk c (hitPay rk c W ρ) = ∑' ph, ρ.law ph * mass W.Q (pick rk c W ρ ph) := by
  let X := fun ℓ => ∑' ph, ρ.law ph * prevalence rk c W.Q W.wall W.G ρ.κ ph ρ.x ρ.u ℓ
  have x : W.mass rk c (hitPay rk c W ρ) =
      mass W.Q (fun ℓ => original rk c W ℓ * X ℓ) := by
    unfold original
    rw [Wit.mass,exchange rk c W.ext W.Q j W.G W.Fl _ W.b X]
    congr 1
    funext fl
    simp only [fixed_change,Real.exp_zero,ENNReal.ofReal_one,one_mul,e,hitPay,
      RCand.avg,X,prevalence,gate,trialRec_eq rk W.Q j]
    rfl
  have y : Borel (original rk c W) :=
    cash_borel k.borel pot W.ext W.Q j W.G W.Fl (fixed_meas _ _ _)
  have b : ∀ ph,Borel (pick rk c W ρ ph) := by
    intro ph n a
    have w := (joint_gate k.borel j c W.Q W.G ph ρ.x ρ.u).mean ρ.κ ρ.u
    exact (y n a).mul (w n a)
  let f := fun ph ℓ => ρ.law ph * pick rk c W ρ ph ℓ
  have m : (fun ℓ => original rk c W ℓ * X ℓ) = (fun ℓ => ∑' ph, f ph ℓ) := by
    funext ℓ
    unfold X
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun ph => mul_left_comm _ _ _
  rw [x,m,mass_tsum W.Q (f:=f) (fun ph n a => measurable_const.mul (b ph n a))]
  exact tsum_congr fun ph => mass_mul W.Q _ (b ph)

theorem all_phases (k : Tools rk) (r : Reserve rk X Cs ps c W.b (shield X.X.P₀))
    (p : Nucleus W.Q R c.D (X.X.d*c.D)) (a : s = (1-8*X.X.d)*c.D)
    (l : 3/2*c.Df ≤ s) (g : Cap rk c W R t) (w : FH.U.WitOk rk W c 1)
    (wall : Unrestr W.Q W.wall) (e : ∀ fl,W.ev fl = 1)
    (side : ρ.u = s) (h : ρ.Ok c.P c.D X.X.d X.X.d W.Q) :
    W.mass rk c (hitPay rk c W ρ) ≤ expE (opening X.X.P₀*c.D^2) * expE t := by
  rw [phase_mass k r.prior.c11 (fun _ y => (wall _ y).1) e]
  let Y := expE (opening X.X.P₀*c.D^2) * expE t
  have v : ∑' ph, ρ.law ph * Y = Y := by rw [ENNReal.tsum_mul_right,h.2.2.1,one_mul]
  refine le_trans ?_ v.le
  apply ENNReal.tsum_le_tsum
  intro ph
  by_cases n : ρ.law ph = 0
  · simp [n]
  exact mul_le_mul_left' (at_phase k r p a l g w wall side h ph n) _

#print axioms all_phases
end FH.RiskF
end

/-
Recover the original mass from the admission event and close the full large-side comparison using only the current rank and measurability hypotheses.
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
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box}
theorem ratio {B C : ℝ≥0∞} (h : er (3/4) ≤ C/B) : B ≤ expE 1 * C := by
  by_cases a : B = 0
  · exact a.trans_le (zero_le _)
  have w : B ≠ ⊤ := by
    intro m
    rw [m,ENNReal.div_top] at h
    exact (show 0 < er (3/4) by unfold er;positivity).not_ge h
  have v := (ENNReal.le_div_iff_mul_le (.inl a) (.inl w)).1 h
  have j : 1 ≤ expE 1 * er (3/4) := by
    unfold expE er
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,ENNReal.one_le_ofReal]
    linarith [Real.add_one_le_exp 1]
  refine le_trans ?_ (mul_le_mul_left' v _)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (zero_le _) j

theorem compare_long (k : Tools rk) (hX : X.Ok) (hc : 0 < Cs) (hp : 0 < ps) :
    Long rk X Cs ps := by
  obtain ⟨Df₀,E⟩ := reserve_early hX hc hp (shield_nn X.X.P₀) rk
  refine ⟨opening X.X.P₀+1,by unfold opening; linarith [shield_nn X.X.P₀],Df₀,?_⟩
  intro c h hr m l W w a e tilt ρ side ok hit R p t g
  have hd : 1 ≤ c.D := by linarith [p.width,p.small]
  have r := E c h hr m hd W.b tilt
  have b : Unrestr W.Q W.wall := by simpa [a] using w.wall
  have y := all_phases k r p rfl l g w b e side ok
  have u : er (3/4) ≤ W.mass rk c (hitPay rk c W ρ) / W.mass rk c (fun _ => 1) := hit
  apply FH.K.up_iff.2
  refine (ratio u).trans ((mul_le_mul_left' y _).trans ?_)
  rw [← expE_add,← expE_add]
  exact expE_le (by nlinarith)

#print axioms compare_long
end FH.RiskF
end

/-
F.20 on the exact Snap34 interface, with all cuts and both ranges discharged.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

variable [FHGR.U.Item3] {M : FH.HI.Local} {rk₀ : FH.B.RankRule}
variable {b : FH.PA.SBas M} {cst : FH.PA.CstF}

theorem live (hM : M.Good) (h₀ : FH.B.RankOk FH.b₀ rk₀) (hl : FH.BR.RankLoc rk₀)
    (hm : FH.U.MeasOk (FH.W.rkF rk₀)) :
    Live M rk₀ b cst := by
  have k : Tools (FH.W.rkF rk₀) := ⟨FH.W.rankOk_of h₀,local_of hl,hm⟩
  exact live_of_long hM hm (fun _ hx _ _ hc _ hp _ _ => compare_long k hx.ok hc hp)

/-- The canonical local measurable rank used in Concrete8. All shared constants in the claim are selected before the scaling exponents and the window. -/
theorem item (hM : M.Good) (b : FH.PA.SBas M) (cst : FH.PA.CstF) :
    ∃ A > 0, ∃ Af > 0, ∃ Cb ≥ 0, ∃ Cσ : ℝ → ℝ, (∀ σ, 0 < Cσ σ) ∧
    ∀ F : FHG.Fix3, FHGR.U.Adm3 F → F.X.P₀.τ = M.τ → ∀ Cs > 0, ∀ ps > 0,
    StdAt (FH.P.modelP M (FH.R6.prefB M b cst)) Cs ps →
    FH.U.R3.Core_F20_cut (FH.W.rkF (FH.K.rkK FH.b₀)) (XF F Cs ps)
      A Af Cb (Cσ F.X.P₀.σ) :=
  live (b:=b) (cst:=cst) hM (FH.K.rkK_ok _) (FH.K.rkK_loc _) (FH.K.measOk_of (FH.K.rkK_M _))

#print axioms live
#print axioms item
end FH.RiskF
end

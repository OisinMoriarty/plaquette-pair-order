import FH.RCB_Graph

/-
The deterministic half-test and the averaged successful trial cover all histories. No randomization of its phase law is used.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

theorem trial_split (ℓ : List Ev) :
    pay E rk c b Q lam G Fl o f ℓ ≤
      pay E rk c b Q lam G Fl o (some (fresh x u)) ℓ +
        2 * (pay E rk c b Q lam G Fl o f ℓ * prevalence rk c Q lam G (1/8) fixedPhase x u ℓ) := by
  let p := prevalence rk c Q lam G (1/8) fixedPhase x u ℓ
  by_cases y : p < 1/2
  · refine le_add_right ?_
    rw [pay,pay,test,fresh_chance,if_pos y]
    exact mul_le_mul_left' (test_limit rk c Q lam G f ℓ) _
  refine le_add_left ?_
  have a : 1 ≤ p*2 := (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp (le_of_not_gt y)
  have z := mul_le_mul_left' a (pay E rk c b Q lam G Fl o f ℓ)
  rw [mul_one,← mul_assoc,mul_comm _ 2] at z
  exact z

theorem mean_trial (m : FH.U.MeasOk rk) (p : plain lam) (g : Weak c.P.ε₀ c.Φ)
    (v : ∀ R ∈ o,Visit R) :
    total E rk c b Q lam G Fl o f ≤
      total E rk c b Q lam G Fl o (some (fresh x u)) +
        2 * mass Q (fun ℓ => pay E rk c b Q lam G Fl o f ℓ *
          prevalence rk c Q lam G (1/8) fixedPhase x u ℓ) := by
  have b₁ := pay_borel (E:=E) m p g v G Q Fl (some (fresh x u)) b
  have b₂ := pay_borel (E:=E) m p g v G Q Fl f b
  have w := (joint_gate m p c Q G fixedPhase x u).mean (1/8) u
  have y : Borel (fun ℓ => pay E rk c b Q lam G Fl o f ℓ *
      prevalence rk c Q lam G (1/8) fixedPhase x u ℓ) :=
    fun n e => (b₂ n e).mul (w n e)
  rw [total,total,← mass_mul Q _ y,← mass_sum Q b₁]
  exact FH.RiskF.mass_mono Q (fun ℓ => trial_split ℓ)


theorem unit_step (h : 0 ≤ r) (j : 2*r ≤ u) (hu : 1024 ≤ u) :
    rebateAt u * q + 2*(cheap u * q) ≤ rebateAt r * q := by
  have z : (3:ℝ≥0∞) ≤ expE 2 := by
    rw [show (3:ℝ≥0∞) = ENNReal.ofReal (3:ℝ) by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp 2])
  have i : 2 + -(u^2)/2 ≤ -(r^2)/2 := by
    nlinarith [pow_le_pow_left₀ (by linarith : 0 ≤ 2*r) j 2]
  have q := rate_small (show 0 ≤ u by linarith) le_rfl
  rw [← mul_assoc,← add_mul]
  refine mul_le_mul' ((add_le_add_left (mul_le_mul_left' q 2) (rebateAt u)).trans ?_) le_rfl
  rw [show rebateAt u + 2*rebateAt u = 3*rebateAt u by ring]
  refine (mul_le_mul' z le_rfl).trans ?_
  rw [rebateAt,← expE_add]
  exact expE_le i


namespace Room
variable (h : Room rk X c Cs C4 W)
include h
theorem one_step (a : Pending c X.X.d W G Fl) (z : lowerLevel rk c X.X.d W n)
    (i : W.Q.deep x (X.X.d*c.D)) (sp : Sparse x Fl) (pr : Progress W G Fl x n)
    (lo : 3/2*c.Df ≤ u) (hi : u ≤ c.D/c.P.K) (y : Eligible c x G u f)
    (h₀ : 0 ≤ r) (h₁ : 2*r ≤ u)
    (next : total W.ext rk c 0 W.Q W.wall G Fl none (some (fresh x u)) ≤
      rebateAt u * cover c W) :
    total W.ext rk c 0 W.Q W.wall G Fl none f ≤ rebateAt r * cover c W := by
  have u₀ := h.auth.start.trans (h.auth.floor_le.trans lo)
  have B := pay_borel (E:=W.ext) (o:=none) h.auth.tools.borel h.plain_ h.auth.pot (by simp)
    G W.Q Fl f 0
  have g := average (ph:=fixedPhase) (c:=c) (G:=G) (x:=x) (κ:=1/8) (u:=u)
    (C:=cheap u*cover c W) h.auth.tools.borel h.plain_ B (by linarith)
    (fun v hv => h.inner_exit a z i sp pr lo hi y (fits fixedPhase x u₀ hv))
  exact (mean_trial h.auth.tools.borel h.plain_ h.auth.pot (by simp)).trans
    ((add_le_add next (mul_le_mul_left' g 2)).trans (unit_step h₀ h₁ u₀))


#print axioms one_step
end Room
end FH.RiskC
end

/-
The deterministic ladder reaches the parent at the allowed F ratio. With no flag a full edge pays at the terminal side.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

theorem small_cover (C : Case) (W : Wit) :
    rebateAt 128 * cover C W ≤ baseZ C W := by
  rw [rebateAt,cover,← mul_assoc,← expE_add]
  exact (mul_le_mul' (show expE (-(128^2)/2+2) ≤ 1 from
    (expE_le (by norm_num : (-(128^2)/2+2:ℝ) ≤ 0)).trans_eq (by simp [expE])) le_rfl).trans_eq
      (one_mul _)

namespace Room
variable (h : Room rk X c Cs C4 W)
include h
theorem ladder (a : Pending c X.X.d W G Fl) (z : lowerLevel rk c X.X.d W n)
    (i : W.Q.deep x (X.X.d*c.D)) (sp : Sparse x Fl) (pr : Progress W G Fl x n)
    (a₀ : ActiveFlag c x c.D F) :
    total W.ext rk c 0 W.Q W.wall G Fl none (some F) ≤ rebateAt F.r * cover c W := by
  let k := (c.P.K:ℝ)
  have k₀ : 256 ≤ k := h.auth.K₀
  have k₁ : 0 < k := by linarith
  have f₀ := h.auth.start.trans a₀.low
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (c.D/F.r) (show 1 < k by linarith)
  have d : c.D ≤ k^j*F.r := (div_lt_iff₀ (show 0 < F.r by linarith)).mp hj |>.le
  clear hj f₀
  induction j generalizing F with
  | zero =>
    rw [pow_zero,one_mul] at d
    linarith [a₀.high,h.auth.radius,h.auth.D,
      mul_le_mul_of_nonneg_right h.auth.ok.x.dd.2 (show 0 ≤ c.D by linarith [h.auth.D])]
  | succ j ih =>
    have y := h.auth.start.trans a₀.low
    have f₁ : k*F.r ≤ c.D := (mul_comm _ _).trans_le ((le_div_iff₀ k₁).mp a₀.high)
    have b₀ := h.auth.B.trans a₀.low
    have f₂ : 2*F.r ≤ k*F.r := by
      linarith [mul_le_mul_of_nonneg_right k₀ (show 0 ≤ F.r by linarith)]
    rcases le_or_gt c.D (2*k^2*F.r) with q|q
    · have w : Trigger W.Q c X.X.d c.D F := ⟨a₀.law,a₀.point ▸ i,b₀,f₁,q⟩
      exact (h.top_exit a w).trans (mul_le_mul' (rate_small (by linarith) (by linarith)) le_rfl)
    have f₃ : k*F.r ≤ c.D/c.P.K := by
      rw [le_div_iff₀ k₁]
      linarith [mul_nonneg (sq_nonneg k) (show 0 ≤ F.r by linarith)]
    have f₄ : 3/2*c.Df ≤ k*F.r := ((div_le_iff₀ k₁).mp a₀.low).trans_eq (mul_comm _ _)
    have f₅ : floorSide c ≤ k*F.r := h.auth.floor_le.trans f₄
    refine h.one_step a z i sp pr f₄ f₃
      (f:=some F) ⟨f₄,a₀.point,a₀.law,y,b₀,rfl⟩ (by linarith) f₂ ?_
    refine ih ⟨rfl,fresh_law _ _,f₅,f₃⟩ ?_
    change c.D ≤ k^j * (k*F.r)
    rwa [← mul_assoc,← pow_succ]


theorem remove_edge (a : Pending c X.X.d W G []) (z : lowerLevel rk c X.X.d W n)
    (b : level W.Q G [] ≤ n+1) (e : ∃ e, Full W.Q G e) :
    total W.ext rk c 0 W.Q W.wall G [] none none ≤ baseZ c W := by
  obtain ⟨x,p,j⟩ := a.rigid.target a.graph e
  let u := 3/2*c.Df
  have sp : Sparse x [] := by simp [Sparse]
  have y : Progress W G [] x n := Or.inr ⟨b,j⟩
  have w := h.ladder a z p sp y (F:=fresh x u)
    ⟨rfl,fresh_law _ _,h.auth.floor_le,h.auth.far⟩
  exact (h.one_step a z p sp y (u:=u) le_rfl h.auth.far (f:=none) ⟨le_rfl,j⟩
    (r:=128) (by norm_num) (by dsimp [u];linarith [h.auth.start,h.auth.floor_le]) w).trans
      (small_cover _ _)

#print axioms remove_edge
#print axioms ladder
end Room
end FH.RiskC
end

/-
Removal of one flagged reserve and induction over flags plus full edges. Both discounts pay the possible terminal parking station.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

theorem pay_toll (h : 1024 ≤ F.r) (hr : F.rho ≤ 2) :
    expE (gain F) * rebateAt F.r * expE 2 ≤ 1 := by
  have u : 0 < F.r := by linarith
  have k : 8*F.r^(3/2:ℝ) ≤ F.r^2 := by
    have t : 8 ≤ F.r^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by norm_num) u.le).mpr (by linarith)
    refine (mul_le_mul_of_nonneg_right t (by positivity : 0 ≤ F.r^(3/2:ℝ))).trans_eq ?_
    rw [← Real.rpow_add u,show (1/2:ℝ)+3/2 = 2 by norm_num,Real.rpow_two]
  rw [rebateAt,← expE_add,← expE_add]
  refine le_trans (expE_le (y:=0) ?_) (by simp [expE])
  unfold gain
  have v : 1 ≤ F.r^(3/2:ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  linarith only [v,k,mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ F.r^(3/2:ℝ))]

theorem pay_permute (m : (F::Fa).Perm Fl) (ℓ : List Ev) :
    pay E rk c b Q lam G Fl o none ℓ =
      expE (gain F) * pay E rk c b Q lam G Fa o (some F) ℓ := by
  let T := fixed c.P G b
  have w : premium Fl = gain F + premium Fa := (m.map _).sum_eq.symm
  have e : energy c E Q lam G Fl T ℓ = gain F + energy c E Q lam G Fa T ℓ := by
    unfold energy;rw [w];ring
  have k : odds rk c.P c.H Fl Q lam G ℓ = chance rk c.P c.H F Q lam G ℓ *
      odds rk c.P c.H Fa Q lam G ℓ := (m.map _).prod_eq.symm
  simp only [pay,test,cash]
  split_ifs
  · dsimp [T] at e
    rw [e,k]
    simp only [expE,Real.exp_add,er,ENNReal.ofReal_mul (Real.exp_pos _).le,mul_one]
    ac_rfl
  simp


namespace Room
variable (h : Room rk X c Cs C4 W)
include h
theorem remove_flag (a : Pending c X.X.d W G Fl) (z : lowerLevel rk c X.X.d W n)
    (b : level W.Q G Fl ≤ n+1) (m : F ∈ Fl) :
    total W.ext rk c 0 W.Q W.wall G Fl none none ≤ baseZ c W := by
  have y := a.flags.scale F m
  have q := h.auth.large.trans y.1
  obtain ⟨Fa,l,p,sp⟩ := separate_flag a.flags h.auth.large m
  have k : level W.Q G Fa ≤ n := by
    unfold FH.RiskF.level at b ⊢
    have w := p.length_eq
    rw [List.length_cons] at w
    omega
  have u := h.ladder (a.sub l) z (a.deep _ m) sp (Or.inl k)
    (F:=F) ⟨rfl,a.flags.law F m,by linarith [h.auth.floor_le,h.auth.cheap,h.auth.df],y.2⟩
  have w := pay_borel (E:=W.ext) (o:=none) h.auth.tools.borel h.plain_ h.auth.pot (by simp)
    G W.Q Fa (some F) 0
  have eq : pay W.ext rk c 0 W.Q W.wall G Fl none none =
      fun ℓ => expE (gain F) * pay W.ext rk c 0 W.Q W.wall G Fa none (some F) ℓ :=
    funext (pay_permute p)
  rw [total,eq,mass_mul W.Q _ w]
  refine (mul_le_mul_left' u (expE (gain F))).trans ?_
  rw [cover,← mul_assoc,← mul_assoc]
  have r := pay_toll q (by linarith [(a.flags.coef F m).2,
    Real.rpow_le_one_of_one_le_of_nonpos h.auth.D (neg_nonpos.mpr h.auth.δ)])
  exact (mul_le_mul' r le_rfl).trans_eq (one_mul _)

theorem clear_all (n : ℕ) : lowerLevel rk c X.X.d W n := by
  induction n with
  | zero =>
    intro G Fl a b
    unfold FH.RiskF.level at b
    have k : Fl = [] := List.length_eq_zero_iff.mp (by omega)
    subst Fl
    refine h.idle_rate a ?_
    rintro ⟨j,m⟩
    have q : 0 < nFull W.Q G := Finset.card_pos.mpr ⟨j,Finset.mem_filter.2 ⟨Finset.mem_univ _,m⟩⟩
    omega
  | succ n ih =>
    intro G Fl a b
    cases Fl with
    | nil =>
      by_cases e : ∃ j, Full W.Q G j
      · exact (h.remove_edge a ih b e).trans (covered _ _)
      exact h.idle_rate a e
    | cons F Fs =>
      exact (h.remove_flag a ih b (List.mem_cons_self ..)).trans (covered _ _)

theorem settle (a : Pending c X.X.d W G Fl) (f : ∀ i,Full W.Q G i) :
    total W.ext rk c 0 W.Q W.wall G Fl none none ≤ baseZ c W := by
  have l := h.clear_all (level W.Q G Fl)
  cases Fl with
  | cons F Fs => exact h.remove_flag a l (Nat.le_succ _) (List.mem_cons_self ..)
  | nil =>
    by_cases n : ∃ j,Full W.Q G j
    · exact h.remove_edge a l (Nat.le_succ _) n
    have nil : G.marks = [] := List.eq_nil_iff_forall_not_mem.2 (by
      intro p m
      obtain ⟨v,_⟩ := marker_origin m
      obtain ⟨e,_⟩ := a.graph.noiso v
      exact n ⟨e,f e⟩)
    have i := inactive (rk:=rk) (E:=W.ext) (c:=c) (t:=0) (a.rigid.station a.graph n)
      h.plain_ (fun y => by rw [nil,add_zero])
    simpa [expE,baseZ] using i

#print axioms settle
#print axioms clear_all
end Room
end FH.RiskC
end

/-
All graph charges and flag rewards are bookkeeping parameters. Reassigning them leaves every actual trial, including random sides and arbitrary phase laws, unchanged.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

def tag (p : ℝ) (G : Graph) : Graph :=
  ⟨G.N,G.node,G.E,fun i => {G.edge i with charge := p}⟩

theorem tag_graph (p : ℝ) (h : FH.U.GraphOk Q G) : FH.U.GraphOk Q (tag p G) :=
  ⟨⟨h.lab,h.kind,h.ends,h.src,h.inc,h.cap,h.dist,h.rule⟩,h.noiso,h.base,h.hist⟩

theorem tag_caps (p : ℝ) (h : LocalRK rk) (V : Box) (G : Graph) :
    capsOf rk V (tag p G) = capsOf rk V G := by
  have e : capOf rk V (tag p G) = capOf rk V G := by
    funext i
    have m := h V (tag p G) G (by constructor <;> intros <;> rfl) i i rfl
    unfold capOf
    rw [m];rfl
  unfold capsOf; rw [e];rfl

def unitFlag (F : Flag) := {F with rho:=1}

theorem tag_test (p : ℝ) (h : LocalRK rk) (c : Case) (F : Flag) (fl : FreeList) :
    (unitFlag F).prob rk c.P c.H ⟨Q,lam,tag p G,fl,false⟩ =
      F.prob rk c.P c.H ⟨Q,lam,G,fl,false⟩ := by
  have i : candRec rk ⟨Q,lam,tag p G,fl,false⟩ = candRec rk ⟨Q,lam,G,fl,false⟩ := by
    funext V
    simp only [candRec,tag_caps p h]
    rfl
  unfold Flag.prob Flag.padm
  rw [i];rfl

theorem unit_flags (h : FlagsOk c.P c.r₀ c.D Q Fl) (w : 1 ≤ c.D) :
    FlagsOk c.P c.r₀ c.D Q (Fl.map unitFlag) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro F m
    obtain ⟨i,n,rfl⟩ := List.mem_map.mp m
    exact h.scale i n
  · intro F m
    obtain ⟨i,n,rfl⟩ := List.mem_map.mp m
    exact h.inside i n
  · exact List.pairwise_map.2 h.disj
  · intro F m
    obtain ⟨i,n,rfl⟩ := List.mem_map.mp m
    exact ⟨zero_le_one,le_add_of_nonneg_right (Real.rpow_nonneg (zero_le_one.trans w) _)⟩
  intro F m
  obtain ⟨i,n,rfl⟩ := List.mem_map.mp m
  exact h.law i n

def demand (c : Case) (G : Graph) (Fl : List Flag) :=
  c.Λ * G.E - (Fl.map fun f => f.r ^ (3/2:ℝ)).sum
def rawKernel (rk : RankRule) (c : Case) (Q : Box) (lam : Record) (E : ExtM)
    (G : Graph) (Fl : List Flag) :=
  ZG c.P c.g 0 c.Φ E Q lam G fun fl =>
    (Fl.map fun f => f.prob rk c.P c.H ⟨Q,lam,G,fl,false⟩).prod

theorem reset (h : LocalRK rk) (g : ∀ e,Full Q G e) (w : plain lam) :
    total E rk c 0 Q lam (tag c.Λ G) (Fl.map unitFlag) none none =
      expE (-(demand c G Fl)) * rawKernel rk c Q lam E G Fl := by
  rw [total_eq w,Zw]
  congr 1
  · have a : ∀ i,Full Q (tag c.Λ G) i := g
    have b : ∀ i, ((tag c.Λ G).edge i).charge = c.Λ := fun _ => rfl
    have d : (tag c.Λ G).E=G.E := rfl
    simp only [expE,demand,a,b,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,d,
      nsmul_eq_mul,List.map_map,Function.comp_def,unitFlag,one_mul,neg_sub]
    ring_nf
  unfold rawKernel
  simp only [List.map_map,Function.comp_def,tag_test _ h,mul_one]
  rfl
#print axioms reset
#print axioms tag_graph
#print axioms unit_flags
end FH.RiskC
end

/-
The local comparison with precisely the unweighted graph and unweighted flags requested by the stage assertion.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu

open FH.BR
variable {X : FHG.Fix3} {Cs C4 u s w Cb C₀ K B : ℝ}
variable {Q : Box} {G : Graph} {c : Case} {rk : RankRule}
variable {Fl : List Flag} {lam : Record} {E : ExtM}
variable {b : Fin 3 → ℝ} {j : ℕ}
open FH.HX.Cu
variable {D d : ℝ} {R : Box}
variable {S : Surgery} {V : Box} {Fi : List Flag} {fee L Df₀ : ℝ} {e : Flag}
variable {F : Flag} {x y z v : V3} {a t r : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

theorem admitted_wall (w : WellFormed Q lam) (p : plain lam) : Unrestr Q lam := by
  intro a i
  obtain ⟨x,y,z,k,t⟩ := w a i
  have b := p a i
  have d := (k b).1
  specialize t (by rw [b];decide)
  refine ⟨b,x,y,z,a.f,?_⟩
  cases q : a.f <;> rw [q] at d t
  all_goals try contradiction
  all_goals
    simp only [faceDepth,t.2 b]
    push_cast
    linarith

def ClearAt (rk : RankRule) (c : Case) : Prop :=
  ∀ Q lam E, Q.IsCube → Q.s=c.D → Admitted c.P c.H Q lam → plain lam → FH.U.ExtOk E Q lam →
    ∀ G Fl, FH.U.GraphOk Q G → (∀ e, Full Q G e) →
      (∀ i, Q.deep (markAt (G.node i)) (Q.s/6)) → FlagsOk c.P c.r₀ Q.s Q Fl →
      (∀ F ∈ Fl,Q.deep F.x (Q.s/6)) →
      rawKernel rk c Q lam E G Fl ≤ expE (demand c G Fl) * Zo c.P c.g 0 c.Φ E Q lam

theorem compare (h : Fund rk X Cs C4 c) : ClearAt rk c := by
  intro Q lam E i s j p d G Fl hg hf hd k m
  let W : Wit := ⟨Q,lam,E,G,Fl,0,fun _ => 1,0,true⟩
  have r : Room rk X c Cs C4 W := ⟨h,admitted_wall j.1 p,d,i,s,j⟩
  have x : X.X.d*c.D+4 ≤ Q.s/6 := by
    rw [s]
    have n := mul_le_mul_of_nonneg_right h.ok.x.dd.2 (zero_le_one.trans h.D)
    linarith [h.start,h.floor_le,h.wide]
  rw [s] at k
  have a : Pending c X.X.d W (tag c.Λ G) (Fl.map unitFlag) :=
    ⟨tag_graph _ hg,fun _ => le_rfl,rigid_start (tag_graph _ hg) hf hd _ x,unit_flags k h.D,by
      intro F u
      obtain ⟨g,y,rfl⟩ := List.mem_map.mp u
      exact (spot_mono (by linarith : X.X.d*c.D ≤ Q.s/6)).trans (m g y)⟩
  have z := r.settle a hf
  change total E rk c 0 Q lam (tag c.Λ G) (Fl.map unitFlag) none none ≤ Zo c.P c.g 0 c.Φ E Q lam at z
  rw [reset h.tools.trim hf p] at z
  have y := mul_le_mul_left' z (expE (demand c G Fl))
  rwa [← mul_assoc,← expE_add,add_neg_cancel,expE,Real.exp_zero,er,ENNReal.ofReal_one,one_mul] at y
#print axioms compare
end FH.RiskC
end

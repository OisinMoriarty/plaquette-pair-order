import FH.RF_Cut

/-
Integrate list payoffs in either order with placement shifts. The swap includes the two countable sums in the unnormalised kernel.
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

variable {Y Z : Pay} {C : ℝ≥0∞} {κ : ℝ}

theorem mass_sum (Q : Box) (h : Borel Y) :
    mass Q (fun ℓ => Y ℓ + Z ℓ) = mass Q Y + mass Q Z := by
  rw [mass_eq,mass_eq,mass_eq,← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  rw [← ENNReal.tsum_add]
  exact tsum_congr fun e => lintegral_add_left (h n e) _

theorem mass_tsum (Q : Box) {f : Phase → Pay} (h : ∀ p,Borel (f p)) :
    mass Q (fun ℓ => ∑' p, f p ℓ) = ∑' p, mass Q (f p) := by
  simp only [mass_eq]
  rw [ENNReal.tsum_comm (f:=fun p n =>
    ∑' e : Fin n → FreeEvent, ∫⁻ ts in simplex Q n, f p (lst ts e))]
  refine tsum_congr fun n => ?_
  rw [ENNReal.tsum_comm (f:=fun p e => ∫⁻ ts in simplex Q n, f p (lst ts e))]
  exact tsum_congr fun e => lintegral_tsum fun p => (h p n e).aemeasurable

def Joint (f : List Ev → V3 → ℝ≥0∞) :=
  ∀ k (e : Fin k → FreeEvent), Measurable fun z : (Fin k → ℝ) × V3 => f (lst z.1 e) z.2

theorem switch (Q : Box) {f : List Ev → V3 → ℝ≥0∞} (h : Joint f) (T : Set V3) :
    mass Q (fun ℓ => ∫⁻ v in T, f ℓ v) = ∫⁻ v in T, mass Q (fun ℓ => f ℓ v) := by
  simp only [mass_eq]
  rw [lintegral_tsum]
  · refine tsum_congr fun k => ?_
    rw [lintegral_tsum]
    · exact tsum_congr fun e => lintegral_lintegral_swap (h k e).aemeasurable
    intro e
    exact (Measurable.lintegral_prod_left' (h k e)).aemeasurable
  intro k
  exact (Measurable.ennreal_tsum fun e => Measurable.lintegral_prod_left' (h k e)).aemeasurable

set_option maxHeartbeats 700000 in
theorem joint_gate (m : FH.U.MeasOk rk) (p : plain lam) (c Q G ph x u) :
    Joint (fun ℓ v => gate rk c Q lam G (some (cand ph x u v)) ℓ) := by
  intro k e
  simp only [gate,trialRec_eq rk Q p]
  have a := (m.adm c.P c.H Q lam G k e ph x).comp
    (show Measurable fun z : (Fin k → ℝ) × V3 => (z.1,u,z.2) from
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact a

theorem Joint.weight {f : List Ev → V3 → ℝ≥0∞} (h : Joint f) (i : Borel Y) :
    Joint (fun ℓ v => Y ℓ * f ℓ v) :=
  fun k e => ((i k e).comp measurable_fst).mul (h k e)

theorem Joint.mean {f : List Ev → V3 → ℝ≥0∞} (h : Joint f) (κ u : ℝ) :
    Borel (fun ℓ => placeE κ u (f ℓ)) := by
  intro k e
  exact measurable_const.mul (Measurable.lintegral_prod_right' (h k e))
#print axioms switch
#print axioms Joint.mean
#print axioms mass_tsum
end FH.RiskF
end

/-
Finite prescribed times cost zero in the placement average. This covers arbitrary shift parameters and both uses of averaging.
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
variable {Y : Pay} {C : ℝ≥0∞} {κ : ℝ}
theorem avoid (x : V3) (u : ℝ) (ph : Phase) (G : Graph) :
    ∀ᵐ v ∂(volume : Measure V3), ∀ i, (G.node i).time ≠ (cand ph x u v).t1 := by
  refine ae_all_iff.2 fun i => ?_
  let a := (G.node i).time - x.2.2 + u/2 - (if 0 < u then u else 1)
  rw [ae_iff]
  have e : {v : V3 | ¬ (G.node i).time ≠ (cand ph x u v).t1} ⊆
      Set.univ ×ˢ (Set.univ ×ˢ ({a}:Set ℝ)) := by
    intro v m
    have z := not_not.mp m
    simp only [Box.t1,cand] at z
    exact ⟨Set.mem_univ _,Set.mem_univ _,Set.mem_singleton_iff.mpr (by unfold a; linarith)⟩
  apply measure_mono_null e
  rw [Measure.volume_eq_prod,Measure.prod_prod,Measure.volume_eq_prod,Measure.prod_prod]
  simp

theorem joint_mean {Z : List Ev → V3 → ℝ≥0∞} (q : Joint Z) (y : Borel Y)
    (Q : Box) (κ u : ℝ) :
    mass Q (fun ℓ => Y ℓ * placeE κ u (Z ℓ)) =
      placeE κ u (fun v => mass Q (fun ℓ => Y ℓ * Z ℓ v)) := by
  let K := fun ℓ v => Y ℓ * Z ℓ v
  have i : Joint K := q.weight y
  have k : Borel (fun ℓ => ∫⁻ v in cubeS κ u, K ℓ v) :=
    fun n e => Measurable.lintegral_prod_right' (i n e)
  unfold placeE
  rw [← switch Q i,← mass_mul Q _ k]
  rw [mass_eq,mass_eq]
  refine tsum_congr fun n => tsum_congr fun e => lintegral_congr fun ts => ?_
  have p : Measurable (Z (lst ts e)) :=
    (q n e).comp (show Measurable (fun v : V3 => (ts,v)) from measurable_const.prodMk measurable_id)
  unfold K
  rw [mul_left_comm,lintegral_const_mul _ p]

def prevalence (rk : RankRule) (c : Case) (Q : Box) (lam : Record) (G : Graph)
    (κ : ℝ) (ph : Phase) (x : V3) (u : ℝ) : Pay := fun ℓ =>
  placeE κ u (fun v => gate rk c Q lam G (some (cand ph x u v)) ℓ)

theorem average (m : FH.U.MeasOk rk) (p : plain lam) (h : Borel Y)
    (hu : 0 < κ*u)
    (a : ∀ v ∈ cubeS κ u, (∀ i,(G.node i).time ≠ (cand ph x u v).t1) →
      mass Q (fun ℓ => Y ℓ * gate rk c Q lam G (some (cand ph x u v)) ℓ) ≤ C) :
    mass Q (fun ℓ => Y ℓ * prevalence rk c Q lam G κ ph x u ℓ) ≤ C := by
  unfold prevalence
  rw [joint_mean (joint_gate m p c Q G ph x u) h]
  refine le_trans ?_ (placeE_const hu C).le
  unfold placeE
  exact mul_le_mul_left' (lintegral_mono_ae
    ((ae_restrict_iff' (meas_cube1 κ u)).2 ((avoid x u ph G).mono fun v hv hv' => a v hv' hv))) _

#print axioms average
end FH.RiskF
end

/-
One fixed phase and the deterministic half-threshold test replace all random trial lists in the clearing iteration. The price at each level is two times the mean for a single placed exit.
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
def fixedPhase : Phase := ⟨(0,0),false,false,false⟩
def fresh (x : V3) (u : ℝ) : Flag :=
  ⟨x,u,0,.half,false,fun p => if p = fixedPhase then 1 else 0⟩
theorem fresh_law (x : V3) (u : ℝ) : ∑' p,(fresh x u).law p = 1 := by
  simp [fresh]
theorem fresh_chance (ℓ : List Ev) :
    chance rk c.P c.H (fresh x u) Q lam G ℓ =
      if prevalence rk c Q lam G (1/8) fixedPhase x u ℓ < 1/2 then 1 else 0 := by
  unfold chance Flag.avg
  simp [fresh,ite_mul,prevalence,gate]
  rw [tsum_eq_single fixedPhase]
  · simp
  intro p hp
  simp [hp]
theorem test_limit (rk c Q lam G f ℓ) :
    test rk c Q lam G f ℓ ≤ 1 := by
  cases f with
  | none => exact le_rfl
  | some F => exact chance_le rk c.P c.H F Q lam G ℓ
theorem fresh_pointwise (ℓ : List Ev) :
    density rk c b Q lam G Fl o f ℓ ≤
      density rk c b Q lam G Fl o (some (fresh x u)) ℓ +
        2 * (density rk c b Q lam G Fl o f ℓ * prevalence rk c Q lam G (1/8) fixedPhase x u ℓ) := by
  let p := prevalence rk c Q lam G (1/8) fixedPhase x u ℓ
  by_cases y : p < 1/2
  · refine le_add_right ?_
    rw [density,density,test,fresh_chance,if_pos y]
    exact mul_le_mul_left' (test_limit rk c Q lam G f ℓ) _
  refine le_add_left ?_
  have a : 1 ≤ p*2 := (ENNReal.div_le_iff (by norm_num) (by norm_num)).mp (le_of_not_gt y)
  have z := mul_le_mul_left' a (density rk c b Q lam G Fl o f ℓ)
  rw [mul_one,← mul_assoc,mul_comm _ 2] at z
  exact z

theorem fresh_bound (m : FH.U.MeasOk rk) (p : plain lam) (g : FH.U.PotOkM c.P.ε₀ c.Φ)
    (v : ∀ R ∈ o,Visit R) :
    tally rk c b Q lam G Fl o f ≤
      tally rk c b Q lam G Fl o (some (fresh x u)) +
        2 * mass Q (fun ℓ => density rk c b Q lam G Fl o f ℓ *
          prevalence rk c Q lam G (1/8) fixedPhase x u ℓ) := by
  have b₁ := density_borel m p g v G Q Fl (some (fresh x u)) b
  have b₂ := density_borel m p g v G Q Fl f b
  have w := (joint_gate m p c Q G fixedPhase x u).mean (1/8) u
  have y : Borel (fun ℓ => density rk c b Q lam G Fl o f ℓ *
      prevalence rk c Q lam G (1/8) fixedPhase x u ℓ) :=
    fun n e => (b₂ n e).mul (w n e)
  rw [tally,tally,← mass_mul Q _ y,← mass_sum Q b₁]
  exact mass_mono Q (fun ℓ => fresh_pointwise ℓ)

#print axioms fresh_law
#print axioms fresh_bound
end FH.RiskF
end

/-
One clearing step at a fixed radius. The two costs contract to half the square at the preceding radius, with room for the initial premium.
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

def rebateAt (r : ℝ) := expE (-(r^2)/2)
theorem rate_small (h : 0 ≤ r) (j : r ≤ u) : cheap u ≤ rebateAt r := by
  exact expE_le (by nlinarith)
theorem rate_step (h : 0 ≤ r) (j : 2*r ≤ u) (hu : 1024 ≤ u) :
    rebateAt u * expE t + 2*(cheap u * expE t) ≤ rebateAt r * expE t := by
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

namespace Scope
variable (h : Scope rk X Cs ps c W A R s t)
include h

theorem one_step (a : Current c W A s G Fl) (z : Below rk c W A s t n)
    (i : A.deep x (X.X.d*s)) (sp : Sparse x Fl) (pr : Progress W G Fl x n)
    (lo : floorSide c ≤ u) (hi : u ≤ s/c.P.K) (y : Eligible c x G u f)
    (h₀ : 0 ≤ r) (h₁ : 2*r ≤ u)
    (next : tally rk c W.b W.Q W.wall G Fl (some A) (some (fresh x u)) ≤
      rebateAt u * expE t) :
    tally rk c W.b W.Q W.wall G Fl (some A) f ≤ rebateAt r * expE t := by
  have u₀ := h.funds.start.trans lo
  have B := density_borel h.tools.borel h.plain_ h.funds.prior.c11 h.gate_visit
    G W.Q Fl f W.b
  have g := average (ph:=fixedPhase) (c:=c) (G:=G) (x:=x) (κ:=1/8) (u:=u)
    (C:=cheap u*expE t) h.tools.borel h.plain_ B (by linarith)
    (fun v hv => h.inner_exit a z i sp pr lo hi y (fits fixedPhase x u₀ hv))
  exact (fresh_bound h.tools.borel h.plain_ h.funds.prior.c11 h.gate_visit).trans
    ((add_le_add next (mul_le_mul_left' g 2)).trans (rate_step h₀ h₁ u₀))

#print axioms one_step
end Scope
end FH.RiskF
end

/-
Iterate through a geometrically increasing sequence. The surrounding exit keeps the original extra test, while the continuing branch uses a fresh deterministic half-test.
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

structure ActiveFlag (c : Case) (x : V3) (s : ℝ) (F : Flag) : Prop where
  point : x = F.x
  law : ∑' p,F.law p = 1
  low : floorSide c ≤ F.r
  high : F.r ≤ s/c.P.K

namespace Scope
variable (h : Scope rk X Cs ps c W A R s t)
include h

theorem ladder (a : Current c W A s G Fl) (z : Below rk c W A s t n)
    (i : A.deep x (X.X.d*s)) (sp : Sparse x Fl) (pr : Progress W G Fl x n)
    (a₀ : ActiveFlag c x s F) :
    tally rk c W.b W.Q W.wall G Fl (some A) (some F) ≤ rebateAt F.r * expE t := by
  let k := (c.P.K:ℝ)
  have k₀ : 256 ≤ k := h.funds.K₀
  have k₁ : 0 < k := by linarith
  have f₀ := h.funds.start.trans a₀.low
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (s/F.r) (show 1 < k by linarith)
  have d : s ≤ k^j*F.r := (div_lt_iff₀ (show 0 < F.r by linarith)).mp hj |>.le
  clear hj f₀
  induction j generalizing F with
  | zero =>
    rw [pow_zero,one_mul] at d
    linarith [a₀.high,h.radius,h.where_.one,
      mul_le_mul_of_nonneg_right h.funds.ok.x.dd.2 (show 0 ≤ s by linarith [h.where_.one])]
  | succ j ih =>
    have y := h.funds.start.trans a₀.low
    have f₁ : k*F.r ≤ s := (mul_comm _ _).trans_le ((le_div_iff₀ k₁).mp a₀.high)
    have b₀ := h.funds.B.trans a₀.low
    have f₂ : 2*F.r ≤ k*F.r := by
      linarith [mul_le_mul_of_nonneg_right k₀ (show 0 ≤ F.r by linarith)]
    rcases le_or_gt s (2*k^2*F.r) with q|q
    · have w : Trigger A c X.X.d s F := ⟨a₀.law,a₀.point ▸ i,b₀,f₁,q⟩
      exact (h.top_exit a w y).trans (mul_le_mul' (rate_small (by linarith) (by linarith)) le_rfl)
    have f₃ : k*F.r ≤ s/c.P.K := by
      rw [le_div_iff₀ k₁]
      linarith [mul_nonneg (sq_nonneg k) (show 0 ≤ F.r by linarith)]
    have f₄ : 3/2*c.Df ≤ k*F.r := ((div_le_iff₀ k₁).mp a₀.low).trans_eq (mul_comm _ _)
    have f₅ : floorSide c ≤ k*F.r := h.funds.floor_le.trans f₄
    refine h.one_step a z i sp pr f₅ f₃
      (f:=some F) ⟨f₄,a₀.point,a₀.law,y,b₀,rfl⟩ (by linarith) f₂ ?_
    refine ih ⟨rfl,fresh_law _ _,f₅,f₃⟩ ?_
    change s ≤ k^j * (k*F.r)
    rwa [← mul_assoc,← pow_succ]
#print axioms ladder
end Scope
end FH.RiskF
end

/-
With no deep surviving flag a central vertex witnesses a full edge. The first radius lies in the terminal range, including when the outer side is just above its lower endpoint.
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
theorem deep_core (i : x ∈ R.set) : A.deep x (X.X.d*s) := by
  have p := h.where_.core
  have z : 0 ≤ X.X.d*c.D := by linarith [h.where_.wide]
  have a := (margin_iff (by positivity : 0 ≤ 3*(X.X.d*c.D))).mp p x i
  exact (spot_mono (by linarith [h.where_.test_band h.funds.ok.x.dd.1.le,h.low])).trans a

theorem sparse_core (a : Current c W A s G Fl)
    (d : ∀ F ∈ Fl, ¬A.deep F.x (X.X.d*s)) (j : x ∈ R.set) : Sparse x Fl := by
  intro F m q
  have p := h.where_.core
  have v : 0 ≤ X.X.d*c.D := by linarith [h.where_.wide]
  have r := (margin_iff (by positivity : 0 ≤ 3*(X.X.d*c.D))).mp p x j
  have l : F.r ≤ X.X.d*c.D/8 := by
    refine (a.flags.scale F m).2.trans ?_
    rw [div_le_iff₀ (show (0:ℝ) < c.P.K by linarith [h.funds.K₀])]
    linarith only [mul_le_mul_of_nonneg_right h.funds.kd (zero_le_one.trans h.funds.D)]
  exact d F m (fun y hy => r (spot_add hy (spot_swap q)
    (by linarith [h.where_.test_band h.funds.ok.x.dd.1.le])))

theorem remove_edge (a : Current c W A s G Fl) (z : Below rk c W A s t n)
    (b : level W.Q G Fl ≤ n+1)
    (d : ∀ F ∈ Fl, ¬ A.deep F.x (X.X.d*s)) (i : Fin G.N) (j : Here R (G.node i)) :
    tally rk c W.b W.Q W.wall G Fl (some A) none ≤ expE t := by
  let x := markAt (G.node i)
  let u := min (3/2*c.Df) (s/c.P.K)
  have p : x ∈ R.set := point_in j
  have g : Target x G := node_target a.graph i
  have y : Progress W G Fl x n := Or.inr ⟨b,g⟩
  have w : floorSide c ≤ u := le_min h.funds.floor_le (div_le_div_of_nonneg_right h.lo (Nat.cast_nonneg _))
  have r := h.deep_core p
  have k := h.sparse_core a d p
  have e := h.ladder a z r k y (F:=fresh x u) ⟨rfl,fresh_law _ _,w,min_le_right _ _⟩
  have j := h.one_step a z r k y w (min_le_right _ _) (f:=none)
    ⟨min_le_left _ _,g⟩ le_rfl (by linarith [h.funds.start]) e
  simpa [rebateAt,expE] using j
#print axioms remove_edge
end Scope
end FH.RiskF
end

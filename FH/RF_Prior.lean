import FH.RF_Transfer
import FH.RF_Bound
import FH.K_Pl
import FH.F_Cite4
import FH.HX_WP

/-
Upper bound on all recutting charges under the second admission test.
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
theorem cap_test (h : Admitted c.P c.H V lam) :
    (lam.caps.length:ℝ) ≤ V.s ^ (2+3*c.P.σ) := by
  have m : lam.caps.length ≤ lam.clock.length := by
    unfold Record.clock Record.caps
    rw [List.length_map]
    have q : (lam.acts.filter fun a => decide (a.kind ≠ .added)) = lam.acts := by
      apply List.filter_eq_self.mpr
      intro a j
      have k := List.filter_eq_nil_iff.mp h.2.1 a j
      simpa using k
    rw [q]
    exact List.length_filter_le ..
  have k := FH.K.clock_le (J := lastLevel c.P.B V.s) h.1
  have e := h.2.2.2.1
  simp only [test2,tol₀,one_mul] at e
  exact (Nat.cast_le.mpr (m.trans k)).trans e

theorem square_fee (h : V.IsCube) (hs : V.s = u) (hu : 1024 ≤ u) :
    ((bdC V).card:ℝ) ≤ 48*u^2 := by
  obtain ⟨_,he,hw,hl⟩ := h
  rw [hs] at hw hl
  norm_num [b₀, abs_le] at hw
  refine (bdC_card (show 1 ≤ V.len by linarith)).trans ?_
  unfold FH.B.bArea
  rw [← he,hl]
  have a : (V.L1:ℝ) ≤ 2*u := by linarith
  have b : 0 ≤ u := by linarith
  nlinarith [mul_le_mul a a (Nat.cast_nonneg _) (by linarith),
     mul_le_mul_of_nonneg_right a b]

theorem cost_test (a : Admitted c.P c.H S.V lam)
    (p : lam.caps.Perm (capsOf S.rk S.V S.G)) (h : S.V.IsCube)
    (hs : S.V.s = u) (hu : 1024 ≤ u) (hσ : 0 < c.P.σ) (hL : 0 ≤ L) :
    S.cost (L*u^2) ≤ (L+500)*u^(2+3*c.P.σ) := by
  have k := cap_test a
  rw [hs,p.length_eq] at k
  have w := square_fee h hs hu
  have i : u^2 ≤ u^(2+3*c.P.σ) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  simp only [Surgery.cost,Surgery.costIn,Surgery.costOut,Surgery.charges,Nat.cast_add]
  linarith only [k,w,i,sq_nonneg u,mul_le_mul_of_nonneg_left i hL]
#print axioms cost_test
end FH.RiskF
end

/-
Uniform cutoffs below which neither prior may be invoked. Both losses are paid uniformly above the cutoff.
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
def penalty (P : Params) (Cs C4 L : ℝ) :=
   2 * (cV P Cs + 1056*P.τ) + C4 + L + 600

structure Budget (P : Params) (Cs C4 L u : ℝ) : Prop where
  low : 1024 ≤ u
  test : (L+503)*u^(2+3*P.σ) ≤ u^(2+49*P.σ)
  edge : penalty P Cs C4 L * u^(3+7*P.σ) ≤ 1/16*u^4

theorem budget_late (h : X.Ok) (Cs C4 L : ℝ) :
    ∀ᶠ u : ℝ in atTop, Budget X.X.P₀ Cs C4 L u := by
  obtain ⟨p,a,_,_,t,_⟩ := h.x.g11
  have g := h.x.g12.2.2
  filter_upwards [eventually_ge_atTop (1024:ℝ), FH.small_pow
      (show 2+3*X.X.P₀.σ < 2+49*X.X.P₀.σ by linarith) (L+503) (show (0:ℝ) < 1 by norm_num),
    FH.small_pow (show 3+7*X.X.P₀.σ < 4 by linarith) (penalty X.X.P₀ Cs C4 L)
      (show (0:ℝ) < 1/16 by norm_num)] with u p a b
  exact ⟨p,by simpa using a,by norm_cast at b⟩

theorem budget_same {P P₀ : Params} {C4 : ℝ} (h : SameP P₀ P)
    (g : Budget P₀ Cs C4 L u) : Budget P Cs C4 L u := by
  refine ⟨g.low,by rw [h.2.2.1];exact g.test,?_⟩
  simp only [penalty,cV,h.1,h.2.2.1]; exact g.edge

theorem low_amp (hu : 1 ≤ u) (hσ : 0 < c.P.σ)
    (hg : 50*c.P.σ < 1-2*c.P.γ) :
    u^(2+49*c.P.σ) ≤ u^(-c.P.δ) * TT c.P c.H u := by
  have p := zero_lt_one.trans_le hu
  have h : u^(-c.P.γ) ≤ amp c.P c.H u := le_max_left _ _
  calc
    _ ≤ u^(-c.P.δ + (-c.P.γ*2+3)) :=
      Real.rpow_le_rpow_of_exponent_le hu (by unfold Params.δ; linarith)
    _ = u^(-c.P.δ)*((u^(-c.P.γ))^2*u^3) := by
      rw [Real.rpow_add p,Real.rpow_add p,Real.rpow_mul p.le,Real.rpow_two]
      norm_cast
    _ ≤ _ := by unfold TT;gcongr

theorem saving_test {C4 : ℝ} (a : Admitted c.P c.H S.V lam)
    (p : lam.caps.Perm (capsOf S.rk S.V S.G)) (h : S.V.IsCube)
    (hs : S.V.s = u) (hσ : 0 < c.P.σ) (hg : 50*c.P.σ < 1-2*c.P.γ) (hL : 0 ≤ L)
    (cash : Budget c.P Cs C4 L u) :
    -(u^(-c.P.δ)*TT c.P c.H u) + 2*FH.U.τc u ≤ -(u^2) + - S.cost (L*u^2) := by
  have hu : 1 ≤ u := by linarith [cash.low]
  have i : u^2 ≤ u^(2+3*c.P.σ) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hu (by linarith)
  unfold FH.U.τc
  linarith only [i,one_le_pow₀ hu (n:=2), cost_test a p h hs cash.low hσ hL,
    cash.test,low_amp (c:=c) hu hσ hg]
#print axioms saving_test
#print axioms budget_late
end FH.RiskF
end

/-
Terms available simultaneously for every exit from the clearing recursion.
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
def floorSide (c : Case) := 3/2*c.Df / c.P.K

structure Reserve (rk : RankRule) (X : FHG.Fix3) (Cs ps : ℝ) (c : Case)
    (b : Fin 3 → ℝ) (L : ℝ) : Prop where
  ok : X.Ok
  hcs : 0 < Cs
  hps : 0 < ps
  hL : 0 ≤ L
  prior : FH.U.SPrior rk (XF X Cs ps) c
  large : Cs ≤ c.Df
  hF : ∀ s, 3/2*c.Df ≤ s → s ≤ (1-X.X.cgap)*c.D →
    FH.U.AssertFt rk (XF X Cs ps) c.P c.Λ c.r₀ c.Φ (FH.U.τc s) s
  B : (c.P.B:ℝ) ≤ floorSide c
  enough : ∀ u, floorSide c ≤ u → Budget c.P Cs (XF X Cs ps).C4 L u
  D : 1 ≤ c.D
  H : c.H ≠ 0
  pin : B9 c.P c.D c.H c.Hact
  tilt : B10 c.P c.D c.H b

namespace Reserve
variable (r : Reserve rk X Cs ps c b L)
include r

theorem same : SameP X.X.P₀ c.P := r.prior.same
theorem σ : 0 < c.P.σ := by rw [r.same.2.2.1];exact r.ok.x.g11.1
theorem γ : 50*c.P.σ < 1-2*c.P.γ := by
  rw [r.same.2.1,r.same.2.2.1];exact r.ok.x.g11.2.1
theorem γ₀ : 0 ≤ c.P.γ := by rw [r.same.2.1];exact r.ok.gpos.le
theorem θ₀ : 0 ≤ c.P.θ₁ := by rw [r.same.2.2.2.2.1];linarith [r.ok.x.g11.1,r.ok.x.g11.2.2.2.2.1]
theorem δ : 0 ≤ c.P.δ := by unfold Params.δ;linarith [r.σ]
theorem K₀ : (256:ℝ) ≤ c.P.K := by rw [r.same.2.2.2.2.2.2.2.2.2];exact_mod_cast r.ok.x.kk.2.1
theorem kd : 8 ≤ X.X.d*c.P.K := by
  rw [r.same.2.2.2.2.2.2.2.2.2,mul_comm]; exact (div_le_iff₀ r.ok.x.dd.1).1 r.ok.x.kk.2.2
theorem start : 1024 ≤ floorSide c := (r.enough _ le_rfl).low
theorem floor_le : floorSide c ≤ 3/2*c.Df :=
  div_le_self (by linarith [r.prior.par.1]) (by linarith [r.K₀])
theorem cheap : 3*c.Df ≤ c.r₀ := by
  obtain ⟨hd,hΛ,hr,_⟩ := r.prior.par
  have hdf : c.Df ≤ c.Df^4 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 4 by decide)
  have h1 : c.Df ≤ c.Λ := hdf.trans hΛ
  exact (show 3*c.Df ≤ 2*c.Λ^2+1 by nlinarith).trans ((Real.add_one_le_exp _).trans hr)
theorem charge : 24 ≤ c.Λ-c.D^(-c.P.δ) := by
  have hdf : c.Df ≤ c.Df^4 := by simpa using pow_le_pow_right₀ r.prior.par.1 (show 1 ≤ 4 by decide)
  linarith [r.start,r.floor_le,r.prior.par.2.1,Real.rpow_le_one_of_one_le_of_nonpos r.D (neg_nonpos.mpr r.δ)]
theorem unit : n3 b ≤ 1 :=
  (r.tilt.trans (min_le_left _ _)).trans
    (Real.rpow_le_one_of_one_le_of_nonpos r.D (neg_nonpos.mpr r.γ₀))
theorem top (h : u ≤ (1-X.X.cgap)*c.D) : u ≤ c.D :=
  h.trans (by nlinarith [r.D,r.ok.x.gap.1])
theorem rates (lo : floorSide c ≤ u) (hi : u ≤ (1-X.X.cgap)*c.D) :
    B9 c.P u c.H c.Hact ∧ B10 c.P u c.H b := by
  have hu : 0 < u := by linarith [r.start]
  exact ⟨B9_mono r.δ hu (r.top hi) r.pin,B10_mono r.γ₀ r.θ₀ r.δ hu (r.top hi) r.tilt⟩
#print axioms rates
#print axioms charge
end Reserve
end FH.RiskF
end

/-
Choosing the threshold before the case and paying the extra-test estimate for a placed exit.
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
theorem reserve_early (hX : X.Ok) (hc : 0 < Cs) (hp : 0 < ps) (hL : 0 ≤ L)
    (rk : RankRule) : ∃ Df₀ : ℝ, ∀ c : Case, FH.U.SPriorv rk (XF X Cs ps) Df₀ c →
      Range c → B9 c.P c.D c.H c.Hact → 1 ≤ c.D → ∀ b, B10 c.P c.D c.H b →
      Reserve rk X Cs ps c b L := by
  obtain ⟨u,late⟩ := eventually_atTop.1 (budget_late hX Cs (XF X Cs ps).C4 L)
  let P := X.X.P₀
  refine ⟨max Cs (max u P.B * P.K),?_⟩
  intro c h hr h9 hd b h10
  have same : SameP P c.P := h.old.same
  have z : (0:ℝ) < P.K := lt_of_lt_of_le (by norm_num : (0:ℝ)<256)
    (by exact_mod_cast hX.x.kk.2.1)
  obtain ⟨a,k⟩ := max_le_iff.mp h.df
  have l : max u (P.B:ℝ) ≤ floorSide c := by
    rw [floorSide,same.2.2.2.2.2.2.2.2.2,le_div_iff₀ z]; linarith [h.old.par.1]
  have H : c.H ≠ 0 := ne_of_gt (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (mul_pos (cstar_pos _) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hd) _))) hr)
  refine ⟨hX,hc,hp,hL,h.old,a,h.F,?_,?_,hd,H,h9,h10⟩
  · rw [same.2.2.2.2.2.2.2.2.1];exact (le_max_right _ _).trans l
  exact fun s i => budget_same same (late _ ((le_max_left _ _).trans (l.trans i)))

def cheap (u : ℝ) := expE (-(u^2))

structure Trigger (V : Box) (c : Case) (d u : ℝ) (e : Flag) : Prop where
  law : ∑' ph, e.law ph = 1
  deep : V.deep e.x (d*u)
  low : (c.P.B:ℝ) ≤ e.r
  short : c.P.K*e.r ≤ u
  long : u ≤ 2*(c.P.K:ℝ)^2*e.r

theorem trigger_cost (r : Reserve S.rk X Cs ps c b L)
    (lo : 3/2*c.Df ≤ u) (hi : u ≤ (1-X.X.cgap)*c.D)
    (a : S.Valid) (g : S.minC = c.Λ - c.D^(-c.P.δ)) (h : S.V.IsCube) (hs : S.V.s = u)
    (f : FlagsOk c.P c.r₀ u S.V Fi) (t : Trigger S.V c X.X.d u e) :
    Contract S c b Fi (some e) (L*u^2) (cheap u) := by
  intro lam ad p
  have l := r.floor_le.trans lo
  have m := r.rates l hi
  have z := S.inner_ok a
  have i : ∀ j, c.Λ - u ^ (-c.P.δ) ≤ (S.G.edge j).charge := by
    intro j
    refine le_trans ?_ (a.charge j)
    rw [g]
    exact sub_le_sub_left (Real.rpow_le_rpow_of_nonpos (by linarith [r.start]) (r.top hi)
      (neg_nonpos.mpr r.δ)) _
  have w := r.hF _ lo hi S.V c.H c.Hact b lam .open_ S.G Fi e h hs r.H m.1 m.2 ad p
    trivial z z.base i f t.law t.deep t.low t.short t.long
  refine w.trans (mul_le_mul' ?_ le_rfl)
  rw [cheap,← expE_add]
  exact expE_le (saving_test ad p h hs r.σ r.γ r.hL (r.enough _ l))

#print axioms reserve_early
#print axioms trigger_cost
end FH.RiskF
end

/-
Pin debit and terminal lower bound for the admitted wall, including infinite prices.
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
def debit (c : Case) (V : Box) (lam : Record) :=
  c.Hact.toReal * (netCount V lam).natAbs

theorem debit_eq (h9 : B9 c.P c.D c.H c.Hact) (h : Admitted c.P c.H V lam) :
    (Hm c.Hact (netCount V lam) : EReal) = (debit c V lam : EReal) := by
  by_cases u : c.Hact = ⊤
  · have z : c.H = ⊤ := top_le_iff.mp (u ▸ h9.2)
    simp [h.2.2.1.2.2.2 z,Hm,debit]
  have d : Hm c.Hact (netCount V lam) = ENNReal.ofReal (debit c V lam) := by
    unfold Hm debit
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal u,ENNReal.ofReal_natCast]
  rw [d,EReal.coe_ennreal_ofReal,max_eq_left (by unfold debit; positivity)]

theorem debited (h9 : B9 c.P c.D c.H c.Hact) (h : Admitted c.P c.H V lam)
    (p : lam.caps.Perm (capsOf rk V G)) (g : FH.GraphOk V G)
    {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    (w : weight c.P c.g b (PhiOnM c.Φ V .open_ G.marks) V lam.wlo lam.whi
      (presG V lam G) ts ev ≠ 0) :
    c.g ^ (FH.B.nPin ev + nSrc V G) ≤ Real.exp (-(debit c V lam)) := by
  by_cases u : c.Hact = ⊤
  · have z : c.H = ⊤ := top_le_iff.mp (u ▸ h9.2)
    simp only [debit,h.2.2.1.2.2.2 z,Int.natAbs_zero,Nat.cast_zero,mul_zero,neg_zero,Real.exp_zero]
    exact pow_le_one₀ (g_nonneg c) (g_le c)
  have d := FH.U.pins_ge g p h.2.1 (fun a i => (h.1 a i).1) w
  refine (pow_le_pow_of_le_one (g_nonneg c) (g_le c) d).trans_eq ?_
  unfold Case.g debit gOf
  rw [if_neg u,← Real.exp_nat_mul];congr 1;ring

theorem lower_debit {z : ℝ≥0∞} {x y : ℝ} (h : (x:EReal) ≤ logZ z + (y:EReal)) :
    expE (x-y) ≤ z := by
  apply FH.HX.Sh.of_lower
  have m := add_le_add_left h ((-y:ℝ):EReal)
  have e : (y:EReal) + -(y:EReal) = 0 := by
    rw [← EReal.coe_neg,← EReal.coe_add,add_neg_cancel,EReal.coe_zero]
  simpa [lower,sub_eq_add_neg,add_comm,add_left_comm,add_assoc,e] using m

theorem vacuum_price (r : Reserve S.rk X Cs ps c b L)
    (lo : floorSide c ≤ u) (hi : u ≤ (1-X.X.cgap)*c.D)
    (a : S.Valid) (k : RankOk S.rk) (h : S.V.IsCube) (hs : S.V.s = u)
    (ad : Admitted c.P c.H S.V lam) (p : lam.caps.Perm (capsOf S.rk S.V S.G)) :
    expE (-((XF X Cs ps).C4 * u ^ (3+7*c.P.σ)) - debit c S.V lam) ≤
      Zo c.P c.g b c.Φ .open_ S.V lam := by
  have g := S.inner_ok a
  have j := FH.W.capsNear_of k g.toGraphOk g.base ad.2.2.1.2.1 p
  obtain ⟨v,w⟩ := r.rates lo hi
  apply lower_debit
  rw [← debit_eq r.pin ad]
  exact r.prior.d4 _ lo hi _ _ _ _ _ .open_ h hs r.H v w ⟨ad,j⟩ trivial
#print axioms vacuum_price
#print axioms debited
end FH.RiskF
end

/-
The terminal edge saving dominates both the bare lower error and all recutting charges on the actual terminal range.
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
set_option maxHeartbeats 650000 in
theorem term_cash {C4 : ℝ} (a : Admitted c.P c.H S.V lam)
    (p : lam.caps.Perm (capsOf S.rk S.V S.G)) (h : S.V.IsCube)
    (hs : S.V.s = u) (hσ : 0 < c.P.σ) (hL : 0 ≤ L)
    (cash : Budget c.P Cs C4 L u) (hu : u ≤ 3/2*c.Df) (hu₀ : c.Df^4 ≤ c.Λ) :
    (cV c.P Cs + 1056*c.P.τ)*S.V.vol + 25 - c.Λ - debit c S.V lam ≤
    -(u^2) + - S.cost (L*u^2) + (-(C4 * u ^ (3+7*c.P.σ)) - debit c S.V lam) := by
  have z : 1 ≤ u := by linarith [cash.low]
  have z₀ := zero_le_one.trans z
  have k := cost_test a p h hs cash.low hσ hL
  have l : u^(2+3*c.P.σ) ≤ u^(3+7*c.P.σ) :=
    Real.rpow_le_rpow_of_exponent_le z (by linarith)
  have m := mul_le_mul_of_nonneg_left l (show 0 ≤ L+500 by linarith)
  have j : u^3 ≤ u^(3+7*c.P.σ) := by
    rw [show u^3 = u^(3:ℝ) by norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le z (by linarith)
  have A := (cube h hs cash.low).2.2.trans (mul_le_mul_of_nonneg_left j (by norm_num))
  have w := c.P.hτ
  have y := mul_le_mul_of_nonneg_left A (show 0 ≤ cV c.P Cs + 1056*c.P.τ by unfold cV; positivity)
  have u4 : u^4 ≤ (2*c.Df)^4 := pow_le_pow_left₀ z₀ (by linarith) 4
  have E := cash.edge
  unfold penalty at E
  linarith only [E,u4,hu₀,y,k,m,j,one_le_pow₀ z (n:=3),pow_le_pow_right₀ z (show 2 ≤ 3 by decide)]

theorem edge_cost (r : Reserve S.rk X Cs ps c b L)
    (lo : floorSide c ≤ u) (hi : u ≤ (1-X.X.cgap)*c.D) (sm : u ≤ 3/2*c.Df)
    (a : S.Valid) (k : RankOk S.rk) (g : S.minC = c.Λ - c.D^(-c.P.δ))
    (h : S.V.IsCube) (hs : S.V.s = u) (e₀ : ∃ i, Full S.V S.G i) :
    Contract S c b [] none (L*u^2) (cheap u) := by
  intro lam ad p
  have j : ∀ i, c.Λ - c.D^(-c.P.δ) ≤ (S.G.edge i).charge := g ▸ a.charge
  have hz := Real.rpow_le_one_of_one_le_of_nonpos r.D (neg_nonpos.mpr r.δ)
  obtain ⟨i,hi'⟩ := e₀
  have zg := (S.inner_ok a).toGraphOk
  have zl : 1 ≤ S.V.len := by rw [h.2.2.2,hs];linarith [r.start]
  have t := gross zg r.unit (fun i _ => r.charge.trans (j i))
    ⟨i,hi',(sub_le_sub_left hz _).trans (j i)⟩ (stand r.prior r.hps r.large).1 r.prior.c11
      zl S.rk lam .open_ (L:=debit c S.V lam) (fun _ _ _ => debited r.pin ad p zg)
  refine (FH.K.up_iff.mp t).trans ?_
  refine le_trans ?_ (mul_le_mul_left' (vacuum_price r lo hi a k h hs ad p) _)
  rw [cheap,← expE_add,← expE_add]
  exact expE_le (term_cash ad p h hs r.σ r.hL (r.enough _ lo) sm r.prior.par.2.1)

#print axioms edge_cost
end FH.RiskF
end

/-
A single recutting inequality for both kinds of exit. The parent estimate is required only for valid recuts.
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
variable {Fo : List Flag} {o : Option Box} {f : Option Flag} {t : ℝ}
structure Tools (rk : RankRule) : Prop where
  rank : RankOk rk
  trim : LocalRK rk
  borel : FH.U.MeasOk rk

def Exit (c : Case) (d u : ℝ) (V : Box) (G : Graph) (Fi : List Flag) : Option Flag → Prop
  | none => Fi = [] ∧ u ≤ 3/2*c.Df ∧ ∃ i, Full V G i
  | some F => FlagsOk c.P c.r₀ u V Fi ∧ 3/2*c.Df ≤ u ∧ Trigger V c d u F

theorem trial_caps (ℓ : List Ev) :
    (trialRec rk Q lam G ℓ V).caps = capsOf rk V G := by
  have a : (hv V ℓ).filter (fun a => a.kind = .cap) = [] := by
    apply List.filter_eq_nil_iff.2
    intro a h
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.1 h
    unfold hv1 at hy
    cases h : y.2 with
    | pin => rw [h] at hy;simp at hy
    | move =>
      rw [h] at hy
      dsimp only at hy
      split_ifs at hy <;> simp at hy <;> rw [hy] <;> simp
  have b : (capsOf rk V G).filter (fun a => a.kind = .cap) = capsOf rk V G :=
    List.filter_eq_self.2 fun a ha => by
      obtain ⟨e,_,rfl⟩ := FH.W.mem_capsOf ha
      rfl
  rw [Record.caps,trialRec,List.filter_append,a,b,List.nil_append]

theorem rebate (r : Reserve S.rk X Cs ps c b L) (k : Tools S.rk)
    (h : S.V.IsCube) (hs : S.V.s = u) (lo : floorSide c ≤ u) (hi : u ≤ (1-X.X.cgap)*c.D)
    (p : plain lam) (ad : ∀ R ∈ o, Visit R) (v : Visit S.V) (w : Clear S.V lam S.G)
    (g : FH.U.GraphOk S.Q S.G)
    (sub : S.V.sites ⊆ S.Q.sites ∧ S.Q.t0 ≤ S.V.t0 ∧ S.V.t1 ≤ S.Q.t1)
    (z : S.minC = c.Λ - c.D^(-c.P.δ)) (charge : ∀ i,S.minC ≤ (S.G.edge i).charge)
    (a : Allocate S.V Fl Fi Fo o f (L*u^2)) (x : Exit c X.X.d u S.V S.G Fi f)
    (bound : S.Valid → tally S.rk c b S.Q lam S.graph Fo o none ≤ expE t) :
    mass S.Q (S.input c b lam Fl o f) ≤ cheap u * expE t := by
  by_cases j : ∀ ℓ,S.input c b lam Fl o f ℓ = 0
  · simp [mass_eq,j]
  push_neg at j
  obtain ⟨ℓ,y⟩ := j
  have q := S.of_adm g sub charge k.rank (Surgery.positive y).2
    (by rw [trial_caps])
  refine le_trans ?_ (mul_le_mul_left' (bound q) _)
  refine Surgery.replace_inner q a k.borel r.prior.c11 r.unit k.trim w ?_ p ad v
  cases f with
  | none =>
    obtain ⟨rfl,sm,edge⟩ := x
    exact edge_cost r lo hi sm q k.rank z h hs edge
  | some F => exact trigger_cost r x.2.1 hi q z h hs x.1 x.2.2

#print axioms rebate
end FH.RiskF
end

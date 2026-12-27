import FH.RCB_Exterior

/-
Factoring the shared exterior through the two kernel payoffs.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site}
variable {L I ℓ : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {E : ExtM} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ} {q : ℝ≥0∞}

def factor (E : ExtM) (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ) (Fo : List Flag)
    (o : Option Box) :=
  kernels c b S.Q S.graph L * expE (centerE E t c b Fo) * t.ballots c Fo o

theorem old (t : Template S lam L) (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (a : Mix S.V L I ℓ) (z : Valid S.Q lam S.G ℓ) (d : away S.G ℓ)
    (ct : Context t E) (g : Weak c.P.ε₀ c.Φ) (hb : n3 b ≤ 1) :
    pay E S.rk c b S.Q lam S.G Fl o e ℓ ≤
    factor E t c b Fo o * expE (S.costIn fee+3) *
      density S.rk c b S.V t.bare S.G Fi none e I := by
  obtain ⟨v,p⟩ := t.forward h a z d
  rw [pay_on z,density_on v,kernels_mul a (S.src h)]
  refine (mul_le_mul' (mul_le_mul' le_rfl (expE_le (FH.RiskC.delta_before h k ct a z p g hb)))
    (Template.votes_before h k a z p c)).trans_eq ?_
  rw [factor,expE_add,expE_add]
  ac_rfl

theorem new (t : Template S lam L) (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (r : LocalRK S.rk) (a : Mix S.V L I ℓ) (d : away S.graph ℓ)
    (ct : Context t E) (g : Weak c.P.ε₀ c.Φ) (b) :
    factor E t c b Fo o * density S.rk c b S.V t.wall Graph.empty [] none none I ≤
      expE (S.costOut + 3) * pay E S.rk c b S.Q lam S.graph Fo o none ℓ := by
  by_cases u : density S.rk c b S.V t.wall Graph.empty [] none none I = 0
  · rw [u,mul_zero]
    exact zero_le _
  have z := density_valid u
  obtain ⟨v,p⟩ := t.backward h a z d
  have eq : nSrc S.Q S.graph = nSrc S.Q S.graph + nSrc S.V Graph.empty := by
    simp [nSrc,Graph.empty]
  have e₀ : votes S.rk c S.V t.wall Graph.empty [] none none I = 1 := by
    simp [votes,odds,gate,test]
  rw [density_on z,pay_on v,kernels_mul a eq,e₀,mul_one,t.votes_after h k r a v c,factor]
  have ζ := expE_le (FH.RiskC.delta_after h ct a v p g Fo b)
  rw [expE_add,expE_add] at ζ
  let K := kernels c b S.Q S.graph L * kernels c b S.V Graph.empty I * t.ballots c Fo o
  refine le_trans ?_ ((mul_le_mul_left' ζ K).trans_eq ?_)
  · exact le_of_eq (by unfold K;ac_rfl)
  · unfold K
    ac_rfl


#print axioms old
#print axioms new
end FH.RiskC
end

/-
Conditional prices including both comparisons at the extra station.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site}
variable {L I ℓ : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {E : ExtM} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ} {q : ℝ≥0∞}

def outsideWeight (E : ExtM) (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ)
    (Fo : List Flag) (o : Option Box) (fee : ℝ) :=
  factor E t c b Fo o * expE (S.costIn fee+3)

def oldPay (E : ExtM) (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ)
    (Fi Fo : List Flag) (o : Option Box) (e : Option Flag) (fee : ℝ) : Pay :=
  fun ℓ => outsideWeight E t c b Fo o fee * density S.rk c b S.V t.bare S.G Fi none e ℓ

def newPay (E : ExtM) (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ)
    (Fo : List Flag) (o : Option Box) (fee : ℝ) (q : ℝ≥0∞) : Pay :=
  fun ℓ => (outsideWeight E t c b Fo o fee * (q * expE (-S.cost (fee+6)))) *
    density S.rk c b S.V t.wall Graph.empty [] none none ℓ

theorem price (m : FH.U.MeasOk S.rk) (g : Weak c.P.ε₀ c.Φ)
    (a : Admitted c.P c.H S.V t.wall) (h : Contract S c b Fi e (fee+6) q) (Fo o) :
    mass S.V (oldPay E t c b Fi Fo o e fee) ≤ mass S.V (newPay E t c b Fo o fee q) := by
  have u := child_meas m t.simple g S.G S.V Fi e b
  have y := replacement_meas g S.rk b S.V t.wall
  unfold oldPay newPay
  rw [mass_mul _ _ u,mass_mul _ _ y,mul_assoc (outsideWeight E t c b Fo o fee)]
  refine mul_le_mul' le_rfl ?_
  rw [← tally,← tally,t.child,empty_tally]
  exact h _ a (t.caps ▸ List.Perm.refl _)

theorem support {k : ℕ} {ts : Fin k → ℝ} {f : Fin k → FreeEvent}
    (a : ts ∈ Sx S.V.t0 S.V.t1 k) (u : newPay E t c b Fo o fee q (lst ts f) ≠ 0) :
    insideM S.V (ms ts f) := by
  have d : density S.rk c b S.V t.wall Graph.empty [] none none (lst ts f) ≠ 0 :=
    fun z => u (by rw [newPay,z,mul_zero])
  exact inside_of_valid (density_valid d) a


theorem new_le (t : Template S lam L) (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (r : LocalRK S.rk) (a : Mix S.V L I ℓ) (d : away S.graph ℓ)
    (ct : Context t E) (g : Weak c.P.ε₀ c.Φ) (b q) :
    newPay E t c b Fo o fee q I ≤ q * pay E S.rk c b S.Q lam S.graph Fo o none ℓ := by
  have u : S.cost (fee+6) = (S.costIn fee+3) + (S.costOut+3) := by
    unfold Surgery.cost Surgery.costIn;ring
  rw [newPay,outsideWeight,u,Template.rebate]
  refine (mul_le_mul_left' (new t h k r a d ct g b) _).trans_eq ?_
  rw [mul_assoc,← mul_assoc (expE _),← expE_add,neg_add_cancel]
  simp [expE]
#print axioms new_le
#print axioms price
end FH.RiskC
end

/-
Replacement in the original exterior. Inputs are first restricted to lists with all free times strictly inside the ambient time interval.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskC
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu
open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site}
variable {L I ℓ : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {E : ExtM} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ} {q : ℝ≥0∞}

def mask (Q : Box) (X : Pay) : Pay := fun ℓ => if InTime Q ℓ then X ℓ else 0

theorem mask_meas {X : Pay} (h : Borel X) (Q : Box) : Borel (mask Q X) := by
  intro n f
  refine Measurable.ite ?_ (h n f) measurable_const
  simp only [InTime,lst_forall,Set.setOf_forall]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i) measurableSet_Ioo

theorem mask_eq (Q : Box) (X : Pay) : mass Q X = mass Q (mask Q X) := by
  apply le_antisymm <;> apply mass_time <;> intro ℓ h <;> rw [mask,if_pos (show InTime Q ℓ from h)]

def input (S : Surgery) (E : ExtM) (c : Case) (b : Fin 3 → ℝ) (lam : Record) (Fl : List Flag)
    (o : Option Box) (e : Option Flag) : Pay := fun ℓ =>
  pay E S.rk c b S.Q lam S.G Fl o e ℓ * gate S.rk c S.Q lam S.G (some S.V) ℓ

theorem positive (u : input S E c b lam Fl o e ℓ ≠ 0) :
    Valid S.Q lam S.G ℓ ∧ Admitted c.P c.H S.V (trialRec S.rk S.Q lam S.G ℓ S.V) := by
  refine ⟨pay_valid (fun z => u (by rw [input,z,zero_mul])),?_⟩
  by_contra n
  exact u (by simp [input,gate,n])

theorem route_marked (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (m : FH.U.MeasOk S.rk) (g : Weak c.P.ε₀ c.Φ) (hb : n3 b ≤ 1)
    (r : LocalRK S.rk) (w : Clear S.V lam S.G) (z : Contract S c b Fi e (fee+6) q)
    (l : Unrestr S.Q lam) (d : FH.U.ExtOk E S.Q lam) :
    Relay S.V S.exceptional (mask S.Q (input S E c b lam Fl o e))
      (fun ℓ => q * pay E S.rk c b S.Q lam S.graph Fo o none ℓ) := by
  intro L _
  by_cases a : ∀ I ℓ, Mix S.V L I ℓ → passes S.exceptional ℓ →
      mask S.Q (input S E c b lam Fl o e) ℓ = 0
  · exact Or.inl a
  push_neg at a
  obtain ⟨I,ℓ,p,d',u⟩ := a
  have τ : InTime S.Q ℓ := by
    by_contra x
    exact u (if_neg x)
  rw [mask,if_pos τ] at u
  have j := positive u
  let t : Template S lam L := ⟨I,ℓ,p,j.1,w,w.still (fun y hy i =>
    d' y hy (Or.inl (Or.inl (Set.mem_singleton_iff.2 i)))) _⟩
  have ct : Context t E := ⟨d,l,τ⟩
  have adm : Admitted c.P c.H S.V t.wall := t.witness ▸ j.2
  refine Or.inr ⟨oldPay E t c b Fi Fo o e fee,newPay E t c b Fo o fee q,
    price m g adm z Fo o,fun _ _ _ a y => support a y,?_⟩
  intro J ℓ' n dy
  have p₁ : away S.G ℓ' := fun y hy v i => dy y hy (Or.inl (Or.inr ⟨v,i.symm⟩))
  have p₂ : away S.graph ℓ' := fun y hy v i => dy y hy (Or.inr ⟨v,i.symm⟩)
  refine ⟨?_,new_le t h k r n p₂ ct g b q⟩
  rw [mask,if_pos (time_of_mix h ct.time n)]
  by_cases j' : input S E c b lam Fl o e ℓ' = 0
  · exact j'.trans_le (zero_le _)
  have y := positive j'
  simp only [input,gate,if_pos y.2,mul_one]
  exact old t h k n y.1 p₁ ct g hb

theorem replace_marked (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (m : FH.U.MeasOk S.rk) (g : Weak c.P.ε₀ c.Φ) (hb : n3 b ≤ 1)
    (r : LocalRK S.rk) (w : Clear S.V lam S.G) (z : Contract S c b Fi e (fee+6) q)
    (l : Unrestr S.Q lam) (d : FH.U.ExtOk E S.Q lam)
    (p : plain lam) (vo : ∀ R ∈ o,Visit R) (v : Visit S.V) :
    mass S.Q (input S E c b lam Fl o e) ≤ q * total E S.rk c b S.Q lam S.graph Fo o none := by
  have i : Borel (input S E c b lam Fl o e) := by
    intro n f
    exact (pay_borel (E:=E) m p g vo S.G S.Q Fl e b n f).mul
      (gate_borel m p S.G S.Q c (o:=some S.V) (by simpa using v) n f)
  have y := pay_borel (E:=E) m p g vo S.graph S.Q Fo none b
  rw [total,← mass_mul _ _ y,mask_eq S.Q (input S E c b lam Fl o e)]
  exact transfer (route_marked h k m g hb r w z l d) S.tiny h.sub.2.1 h.sub.2.2 
    (mask_meas i _) (fun n f => measurable_const.mul (y n f))

#print axioms replace_marked
end FH.RiskC
end

/-
A local clearing lemma can use the weaker of the two F estimates. The terminal estimate is required at the single side 3Df/2.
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
variable {F : Flag} {x y z v : V3} {a t : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

def provision (X : FHG.Fix3) := 2*shield X.X.P₀ + 1200
def loss (c : Case) (u : ℝ) := -(1/2*u^(-c.P.δ)*TT c.P c.H u) + 2*FH.U.τc u

def Regular (rk : RankRule) (c : Case) (d u : ℝ) :=
  ∀ (V : Box) (lam : Record) (E : ExtM) (G : Graph) (Fl : List Flag) (e : Flag),
    V.IsCube → V.s = u → Admitted c.P c.H V lam → lam.caps.Perm (capsOf rk V G) →
    FH.U.ExtOk E V lam → FH.U.GraphOk V G → (∀ i, c.Λ ≤ (G.edge i).charge) →
    FlagsOk c.P c.r₀ u V Fl → Trigger V c d u e →
    Zw rk c.P c.g 0 c.Φ E V lam G c.H Fl
      (fun fl => e.prob rk c.P c.H ⟨V,lam,G,fl,false⟩) ≤
      expE (loss c u) * Zo c.P c.g 0 c.Φ E V lam

def Terminal (c : Case) (C4 u : ℝ) := ∀ (V : Box) (lam : Record),
    V.IsCube → V.s = u → Adm c.P c.H V lam →
    expE (-(C4 * u^(3+7*c.P.σ)) - debit c V lam) ≤ Zo c.P c.g 0 c.Φ .open_ V lam

structure Fund (rk : RankRule) (X : FHG.Fix3) (Cs C4 : ℝ) (c : Case) : Prop where
  ok : X.Ok
  tools : Tools rk
  same : SameP X.X.P₀ c.P
  pot : Weak c.P.ε₀ c.Φ
  stand : FH.B.Stand Cs {c.P with ν := 1}
  df : 1 ≤ c.Df
  lam : c.Df^4 ≤ c.Λ
  rad : Real.exp (2*(c.Λ-1)^2) ≤ c.r₀
  pin : B9 c.P c.D c.H c.Hact
  B : (c.P.B:ℝ) ≤ floorSide c
  enough : ∀ u, floorSide c ≤ u → Budget c.P Cs C4 (provision X) u
  D : 1 ≤ c.D
  far : 3/2*c.Df ≤ c.D/c.P.K
  regular : ∀ u, 3/2*c.Df ≤ u → u ≤ c.D → Regular rk c X.X.d u
  terminal : Terminal c C4 (3/2*c.Df)

namespace Fund
variable (r : Fund rk X Cs C4 c)
include r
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
  div_le_self (by linarith [r.df]) (by linarith [r.K₀])
theorem cheap : 3*c.Df ≤ c.r₀ := by
  have hd := r.df
  have hΛ := r.lam
  have hr := r.rad
  have hdf : c.Df ≤ c.Df^4 := by simpa using pow_le_pow_right₀ hd (show 1 ≤ 4 by decide)
  have h1 : c.Df ≤ c.Λ := hdf.trans hΛ
  have h2 : 1024 ≤ 3/2*c.Df := r.start.trans r.floor_le
  exact (show 3*c.Df ≤ 2*(c.Λ-1)^2+1 by nlinarith).trans ((Real.add_one_le_exp _).trans hr)
theorem charge : 24 ≤ c.Λ := by
  have hdf : c.Df ≤ c.Df^4 := by simpa using pow_le_pow_right₀ r.df (show 1 ≤ 4 by decide)
  linarith [r.start,r.floor_le,r.lam]

theorem large : 1024 ≤ c.r₀ := by linarith [r.cheap,r.start,r.floor_le]
theorem wide : 3/2*c.Df ≤ c.D := r.far.trans (div_le_self (by linarith [r.D]) (by linarith [r.K₀]))
theorem radius : c.D/c.P.K ≤ X.X.d*c.D/8 := by
  rw [div_le_iff₀ (show (0:ℝ) < c.P.K by linarith [r.K₀])]
  linarith only [mul_le_mul_of_nonneg_right r.kd (zero_le_one.trans r.D)]
#print axioms large
#print axioms radius
end Fund
end FH.RiskC
end

/-
One-step prices for admitted cuts. The regular and terminal bounds absorb the boundary, the discarded premiums, and both charges at the parking station.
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

theorem gap_loss (h : Fund rk X Cs C4 c) (a : Admitted c.P c.H S.V lam)
    (p : lam.caps.Perm (capsOf S.rk S.V S.G)) (k : S.V.IsCube) (z : S.V.s = u)
    (l : floorSide c ≤ u) :
    loss c u ≤ -(u^2) + - S.cost (shield X.X.P₀*u^2+6) := by
  have low := h.enough _ l
  have i : 1 ≤ u := by linarith [low.low]
  have b : u^2 ≤ u^(2+3*c.P.σ) := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le i (by linarith [h.σ])
  have d := low.test
  unfold provision at d
  have e : S.cost (shield X.X.P₀*u^2+6) = S.cost (shield X.X.P₀*u^2)+6 := by
    unfold Surgery.cost Surgery.costIn;ring
  unfold loss FH.U.τc
  rw [e]
  linarith only [b,one_le_pow₀ i (n:=2),cost_test a p k z low.low h.σ (shield_nn X.X.P₀),
    d,low_amp (c:=c) i h.σ h.γ]

theorem regular_exit (h : Fund S.rk X Cs C4 c) (lo : 3/2*c.Df ≤ u) (hi : u ≤ c.D)
    (a : S.Valid) (z : S.minC = c.Λ) (k : S.V.IsCube) (s : S.V.s = u)
    (f : FlagsOk c.P c.r₀ u S.V Fi) (t : Trigger S.V c X.X.d u e) :
    Contract S c 0 Fi (some e) (shield X.X.P₀*u^2+6) (cheap u) := by
  intro lam ad p
  have w := h.regular _ lo hi S.V lam .open_ S.G Fi e k s ad p trivial (S.inner_ok a)
    (z ▸ a.charge) f t
  refine w.trans (mul_le_mul' ?_ le_rfl)
  rw [cheap,← expE_add]
  exact expE_le (gap_loss h ad p k s (h.floor_le.trans lo))

theorem unit : n3 0 ≤ 1 := by simp [n3]

theorem terminal_exit (h : Fund S.rk X Cs C4 c) (u₀ : u = 3/2*c.Df)
    (a : S.Valid) (z : S.minC = c.Λ) (k : S.V.IsCube) (s : S.V.s = u)
    (i : ∃ e, Full S.V S.G e) :
    Contract S c 0 [] none (shield X.X.P₀*u^2+6) (cheap u) := by
  intro lam ad p
  obtain ⟨e,i⟩ := i
  have b : ∀ i, c.Λ ≤ (S.G.edge i).charge := z ▸ a.charge
  have g := S.inner_ok a
  have j := FH.W.capsNear_of h.tools.rank g.toGraphOk g.base ad.2.2.1.2.1 p
  have low := h.enough u (h.floor_le.trans_eq u₀.symm)
  have ul : 1 ≤ S.V.len := by rw [k.2.2.2,s];linarith [low.low]
  have w := edge_price g.toGraphOk unit (fun i _ => h.charge.trans (b i))
    ⟨e,i,by linarith [b e]⟩ h.stand h.pot ul S.rk lam .open_ (L:=debit c S.V lam)
    (fun _ _ _ => debited h.pin ad p g.toGraphOk)
  have y := h.terminal _ _ k (s.trans u₀) ⟨ad,j⟩
  rw [← u₀] at y
  refine (FH.K.up_iff.mp w).trans ?_
  refine le_trans ?_ (mul_le_mul_left' y _)
  rw [cheap,← expE_add,← expE_add]
  have u₁ : 1 ≤ u := by linarith [low.low]
  have z₁ : shield X.X.P₀*u^2 + 6 ≤ provision X * u^2 := by
    unfold provision
    linarith only [mul_nonneg (shield_nn X.X.P₀) (sq_nonneg u),one_le_pow₀ u₁ (n:=2)]
  have z₂ : S.cost (shield X.X.P₀*u^2 + 6) ≤ S.cost (provision X * u^2) := by
    unfold Surgery.cost Surgery.costIn;gcongr
  have z₃ : 0 ≤ provision X := by unfold provision;linarith [shield_nn X.X.P₀]
  exact expE_le (by linarith only [z₂,term_cash ad p k s h.σ z₃ low u₀.le h.lam])
#print axioms regular_exit
#print axioms terminal_exit
end FH.RiskC
end

/-
Discarded flag premiums and reassignment at a legal inner exit, using the same geometric separation as F.20.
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
variable {F : Flag} {x y z v : V3} {a t : ℝ} {ph : Phase}
variable {P : Params} {r₀ : ℝ} {Fo Fa : List Flag} {o : Option Box} {f : Option Flag}
open Classical
variable {W : Wit} {A : Box} {n : ℕ} {q : ℝ≥0∞}

theorem burn_marked (h : FlagsOk c.P c.r₀ c.D Q Fl) (r : Fund rk X Cs C4 c)
    (z : V.IsCube) (hs : V.s = u) (hu : 1024 ≤ u)
    (k : ∀ F ∈ Fl, FH.RiskF.Near V F → F.r ≤ u) :
    premium (hot c.P V u Fl) ≤ shield X.X.P₀*u^2 := by
  have a : FlagsOk c.P c.r₀ c.D Q (hot c.P V u Fl) := subflags h List.filter_sublist
  have l : 1 ≤ c.r₀ := by linarith [r.cheap,r.df]
  have k₀ : (1:ℝ) ≤ c.P.K := by linarith [r.K₀]
  have f : ∀ F ∈ hot c.P V u Fl, F.r ≤ u := by
    intro F m
    have w : Burn c.P V u F := of_decide_eq_true (List.mem_filter.1 m).2
    exact k F (List.mem_of_mem_filter m) w.1
  let A := 4*1228800*(c.P.K:ℝ)*u^2
  have p : Packed (hot c.P V u Fl) A := by
    refine ⟨a.disj,fun F m => by linarith [(a.coef F m).2,
      Real.rpow_le_one_of_one_le_of_nonpos r.D (neg_nonpos.mpr r.δ)],?_⟩
    intro T ht
    have y := zero_le_one.trans ht
    have U : 0 ≤ u := by linarith
    refine ⟨⋃ j, slab V (2*u) (c.P.K*T) j,
      (vol_slabs V (by positivity) (by positivity)).trans_eq ?_,?_⟩
    · unfold A
      congr 1
      ring
    intro F m n
    obtain ⟨⟨i,j,g⟩,t⟩ : Burn c.P V u F := of_decide_eq_true (List.mem_filter.1 m).2
    have w : 2*T ≤ 2*(c.P.K*T) := by nlinarith
    refine near_slab (limits z hs hu) (l.trans (a.scale F m).1) (f F m) (n.trans w) j g ?_
    by_cases v : F.r ≤ u/c.P.K
    · exact Or.inr fun b => t ⟨v,b⟩
    left
    have b := (div_lt_iff₀ (zero_lt_one.trans_le k₀)).1 (lt_of_not_ge v)
    linarith only [b,mul_le_mul_of_nonneg_right n (Nat.cast_nonneg c.P.K)]
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt u (show (1:ℝ) < 4 by norm_num)
  have d := p.bound (by unfold A;positivity) j le_rfl
    (fun F m => by simpa using l.trans (a.scale F m).1)
    (fun F m => by simpa using (f F m).trans hj.le)
  rw [← shield_same r.same]
  refine d.trans_eq ?_
  unfold A shield
  ring

theorem enter_marked (r : Fund rk X Cs C4 c) (h : FlagsOk c.P c.r₀ c.D Q Fl)
    (x : Clean c.P V u Fl) (z : 0 < u) (a : u ≤ c.D) :
    FlagsOk c.P c.r₀ u V (enters V Fl) := by
  have k : FlagsOk c.P c.r₀ c.D Q (enters V Fl) := subflags h List.filter_sublist
  exact ⟨fun F m => ⟨(k.scale F m).1,(enters_kept x m).1⟩,
    fun F m => (enters_kept x m).2,k.disj,fun F m => ⟨(k.coef F m).1,
      (k.coef F m).2.trans (add_le_add_left
        (Real.rpow_le_rpow_of_nonpos z a (neg_nonpos.mpr r.δ)) _)⟩,k.law⟩

theorem allocate_marked (r : Fund rk X Cs C4 c) (h : FlagsOk c.P c.r₀ c.D Q Fa)
    (x : Clean c.P V u Fa) (l : Omit Fl Fa t)
    (e₁ : ∀ F ∈ f, Interior V F) (e₂ : ∀ R ∈ o, Watch V R) :
    Allocate V Fl (enters V Fa) (stays V Fa) o f t := by
  have a : 1024 ≤ c.r₀ := by linarith [r.start,r.floor_le,r.cheap]
  have b : (enters V Fa ++ stays V Fa).Perm Fa := List.filter_append_perm _ _
  refine ⟨e₁,e₂,?_,?_,?_,?_⟩
  · intro F m
    have y := a.trans (h.scale F (List.mem_of_mem_filter m)).1
    exact housed y (enters_kept x m).2 (by linarith)
  · exact fun F m => exterior (a.trans (h.scale F (List.mem_of_mem_filter m)).1) (stays_far m)
  · intro f q
    refine (l.1 f q).trans_eq ?_
    rw [← (b.map f).prod_eq,List.map_append,List.prod_append,mul_comm]
  refine l.2.trans_eq ?_
  unfold premium
  rw [← (b.map _).sum_eq,List.map_append,List.sum_append]
  ring

#print axioms burn_marked
#print axioms allocate_marked
end FH.RiskC
end

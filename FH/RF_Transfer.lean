import FH.RF_Filling

/-
List densities with an exterior admission and an optional extra test. These are exactly the marked product weights at the original tilt and price.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}

def Visit (R : Box) := ∃ ph x u v,R = cand ph x u v

def test (rk : RankRule) (c : Case) (Q : Box) (lam : Record) (G : Graph) :
    Option Flag → Pay
  | none => fun _ => 1
  | some F => chance rk c.P c.H F Q lam G

def gate (rk : RankRule) (c : Case) (Q : Box) (lam : Record) (G : Graph) : Option Box → Pay
  | none => fun _ => 1
  | some R => fun ℓ => if Admitted c.P c.H R (trialRec rk Q lam G ℓ R) then 1 else 0

def density (rk : RankRule) (c : Case) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (o : Option Box) (e : Option Flag) : Pay := fun ℓ =>
  cash rk c .open_ Q lam G Fl (fixed c.P G b) ℓ *
    gate rk c Q lam G o ℓ * test rk c Q lam G e ℓ

def tally (rk : RankRule) (c : Case) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (o : Option Box) (e : Option Flag) :=
  mass Q (density rk c b Q lam G Fl o e)

theorem test_borel (m : FH.U.MeasOk rk) (p : plain lam) (G : Graph) (Q : Box) (c) (e) :
    Borel (test rk c Q lam G e) := by
  intro k g
  cases e with
  | none => exact measurable_const
  | some F =>
    simp only [test,chance_eq rk _ _ F Q p G]
    exact FH.U.prob_meas m _ _ _ _ _ _ k g

set_option maxHeartbeats 700000 in
theorem gate_borel (m : FH.U.MeasOk rk) (p : plain lam) (G : Graph) (Q : Box) (c)
    (v : ∀ R ∈ o, Visit R) : Borel (gate rk c Q lam G o) := by
  intro k g
  cases o with
  | none => exact measurable_const
  | some R =>
    obtain ⟨ph,x,u,w,rfl⟩ := v R rfl
    simp only [gate,trialRec_eq rk _ p]
    have a := (m.adm c.P c.H Q lam G k g ph x).comp
      (show Measurable fun ts : Fin k → ℝ => (ts,u,w) from
        measurable_id.prodMk measurable_const)
    exact a

theorem density_borel (m : FH.U.MeasOk rk) (p : plain lam) (g : FH.U.PotOkM c.P.ε₀ c.Φ)
    (v : ∀ R ∈ o, Visit R) (G : Graph) (Q : Box) (Fl) (e) (b) :
    Borel (density rk c b Q lam G Fl o e) := by
  intro k a
  exact ((cash_borel m g .open_ Q p G Fl (fixed_meas _ _ _) k a).mul
    (gate_borel m p G Q c v k a)).mul (test_borel m p G Q c e k a)

theorem density_valid (u : density rk c b Q lam G Fl o e ℓ ≠ 0) : Valid Q lam G ℓ := by
  by_contra n
  exact u (by rw [density,cash,if_neg n,zero_mul,zero_mul])

theorem tally_eq (p : plain lam) :
    tally rk c b Q lam G Fl none none =
      Zw rk c.P c.g b c.Φ .open_ Q lam G c.H Fl (fun _ => 1) := by
  unfold tally density
  simp only [gate,test,mul_one]
  exact fixed_mass rk c .open_ Q p G Fl b

theorem tally_some (p : plain lam) (F : Flag) :
    tally rk c b Q lam G Fl none (some F) =
      Zw rk c.P c.g b c.Φ .open_ Q lam G c.H Fl
        (fun fl => F.prob rk c.P c.H ⟨Q,lam,G,fl,false⟩) := by
  unfold tally density
  simp only [gate,test,mul_one]
  rw [exchange rk c .open_ Q p G Fl (fixed c.P G b) b]
  simp only [fixed_change,Real.exp_zero,ENNReal.ofReal_one,one_mul,chance_eq rk _ _ _ Q p]

#print axioms tally_some
#print axioms density_borel
end FH.RiskF
end

/-
The child kernels used in both directions agree with their Lean definitions, including proposed caps, full edge factors and the tilt against occupation.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}

theorem empty_energy (rk : RankRule) (c : Case) (b : Fin 3 → ℝ)
    (Q : Box) (lam : Record) (ℓ : List Ev) :
    density rk c b Q lam Graph.empty [] none none ℓ =
      wL c.P c.g b (PhiOnM c.Φ Q .open_ []) Q lam.wlo lam.whi lam.timed ℓ := by
  have no : nodes Q Graph.empty = [] := rfl
  have cost : net Q Graph.empty (displacement Graph.empty b) = 0 := by
    simp [net,Graph.empty]
  have z : nSrc Q Graph.empty = 0 := by simp [nSrc,Graph.empty]
  have act : events lam Q Graph.empty ℓ = chron (lam.timed ++ ℓ.map tmE) := by
    rw [events,no,List.append_nil]
  have pow : rate c (fixed c.P Graph.empty b) = ampL c.P c.g b := rfl
  rw [density,gate,test,mul_one,mul_one,cash,wL]
  by_cases h : Valid Q lam Graph.empty ℓ
  · have a : (∀ y ∈ ℓ, y.2.ok Q.sites) ∧ ∃ v, run (chron (lam.timed ++ ℓ.map tmE)) lam.wlo = some v ∧
        ∀ x ∈ Q.sites,v x=lam.whi x := by rw [← act];exact h
    simp only [if_pos h,if_pos a,energy,z,pow,odds,premium,pot,
      ENNReal.ofReal_one,pow_zero,one_mul,List.map_nil,List.prod_nil,List.sum_nil,mul_one,
      show (fixed c.P Graph.empty b).edge=displacement Graph.empty b from rfl,cost,zero_add,act,
      show Graph.empty.marks=[] from rfl]
    rw [ENNReal.ofReal_mul (prod_nn _ (ampL_nn (g_nonneg c)) _)]
    unfold fixed
    rw [add_right_comm]
  have a : ¬ ((∀ y ∈ ℓ, y.2.ok Q.sites) ∧ ∃ v, run (chron (lam.timed ++ ℓ.map tmE)) lam.wlo = some v ∧
      ∀ x ∈ Q.sites,v x=lam.whi x) := by rw [← act];exact h
  simp only [if_neg h,if_neg a]

theorem empty_weight (rk : RankRule) (c : Case) (b : Fin 3 → ℝ)
    (Q : Box) (lam : Record) {k : ℕ} (ts : Fin k → ℝ) (ev : Fin k → FreeEvent) :
    density rk c b Q lam Graph.empty [] none none (lst ts ev) =
      weight c.P c.g b (PhiOnM c.Φ Q .open_ []) Q lam.wlo lam.whi lam.timed ts ev :=
  (empty_energy rk c b Q lam _).trans (weight_wL _ _ _ _ _ _ _ _ _ _).symm

theorem empty_tally (rk : RankRule) (c : Case) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) :
    tally rk c b Q lam Graph.empty [] none none = Zo c.P c.g b c.Φ .open_ Q lam := by
  rw [tally,mass_eq,Zo,ZoF,kernelF]
  simp only [empty_weight,mul_one]

theorem empty_borel (g : FH.U.PotOkM c.P.ε₀ c.Φ) (rk : RankRule)
    (b : Fin 3 → ℝ) (Q : Box) (lam : Record) :
    Borel (density rk c b Q lam Graph.empty [] none none) := by
  intro k e
  simp only [empty_weight]
  exact FH.K.wt_meas _ _ _ g.meas _ _ _ _ _ _ _

namespace Template
variable (t : Template S lam L)
theorem extra (F : Flag) (J : FreeList) (c : Case) :
    F.prob S.rk c.P c.H ⟨S.V,t.bare,S.G,J,false⟩ =
    F.prob S.rk c.P c.H ⟨S.V,t.wall,S.G,J,false⟩ := by
  have m : candRec S.rk ⟨S.V,t.bare,S.G,J,false⟩ =
      candRec S.rk ⟨S.V,t.wall,S.G,J,false⟩ := by
    funext R
    unfold candRec MHist.word MHist.pres
    simp only [Bool.false_eq_true,if_false,t.pres]
    rfl
  unfold Flag.prob Flag.padm
  rw [m]

def request (rk : RankRule) (c : Case) (Q : Box) (lam : Record) (G : Graph) :
    Option Flag → FreeList → ℝ≥0∞
  | none => fun _ => 1
  | some F => fun J => F.prob rk c.P c.H ⟨Q,lam,G,J,false⟩

theorem child (e : Option Flag) (Fi : List Flag) (c : Case) (b : Fin 3 → ℝ) :
    tally S.rk c b S.V t.bare S.G Fi none e =
      Zw S.rk c.P c.g b c.Φ .open_ S.V t.wall S.G c.H Fi
        (request S.rk c S.V t.wall S.G e) := by
  cases e with
  | none =>
    rw [tally_eq t.simple]
    simp only [Zw,ZG,request,t.pres,t.extra _ _ c]
    rfl
  | some F =>
    rw [tally_some t.simple]
    simp only [Zw,ZG,request,t.pres,t.extra _ _ c]
    rfl

#print axioms child
#print axioms empty_tally
#print axioms empty_borel
end Template
end FH.RiskF
end

/-
The old premiums split with a controlled discarded portion. Each retained trial factor is evaluated in its actual parent or child graph, and the exterior admission event is unchanged.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ}

structure Allocate (V : Box) (Fl Fi Fo : List Flag) (o : Option Box) (e : Option Flag)
    (fee : ℝ) : Prop where
  extra : ∀ F ∈ e, Interior V F
  protect : ∀ R ∈ o, Watch V R
  inner : ∀ F ∈ Fi, Interior V F
  outer : ∀ F ∈ Fo, Exterior V F
  sub : ∀ f : Flag → ℝ≥0∞, (∀ F,f F ≤ 1) →
    (Fl.map f).prod ≤ (Fo.map f).prod * (Fi.map f).prod
  pay : premium Fl ≤ fee + premium Fo + premium Fi

def votes (rk : RankRule) (c : Case) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (o : Option Box) (e : Option Flag) (ℓ : List Ev) :=
  odds rk c.P c.H Fl Q lam G ℓ * gate rk c Q lam G o ℓ * test rk c Q lam G e ℓ

namespace Template
def ballots (t : Template S lam L) (c : Case) (Fo : List Flag) (o : Option Box) :=
  votes S.rk c S.Q lam S.G Fo o none t.whole

theorem votes_before (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (a : Mix S.V L I ℓ) (z : Valid S.Q lam S.G ℓ)
    (p : t.Seen (events lam S.Q S.G ℓ) (events t.bare S.V S.G I)) (c : Case) :
    votes S.rk c S.Q lam S.G Fl o e ℓ ≤ t.ballots c Fo o *
      votes S.rk c S.V t.bare S.G Fi none e I := by
  have ex : gate S.rk c S.Q lam S.G o ℓ = gate S.rk c S.Q lam S.G o t.whole := by
    cases o with
    | none => rfl
    | some R => simp only [gate,t.outer_before h a z (k.protect R rfl)]
  have i : test S.rk c S.Q lam S.G e ℓ = test S.rk c S.V t.bare S.G e I := by
    cases e with
    | none => rfl
    | some F => exact inner_flag p h a (k.extra F rfl) _ _
  have f : odds S.rk c.P c.H Fl S.Q lam S.G ℓ ≤
      odds S.rk c.P c.H Fo S.Q lam S.G t.whole * odds S.rk c.P c.H Fi S.V t.bare S.G I := by
    refine (k.sub (fun F => chance S.rk c.P c.H F S.Q lam S.G ℓ)
      (fun F => chance_le _ _ _ _ _ _ _ _)).trans_eq ?_
    refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun F u => ?_))
      (congrArg List.prod (List.map_congr_left fun F u => ?_))
    · exact chance_same (k.outer F u).1 (fun R b => t.outer_before h a z ((k.outer F u).2 R b))
    exact inner_flag p h a (k.inner F u) _ _
  unfold ballots votes
  rw [ex,i,test,gate,mul_one,mul_one]
  exact (mul_le_mul' (mul_le_mul' f le_rfl) le_rfl).trans_eq (by ac_rfl)

theorem votes_after (t : Template S lam L) (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (r : LocalRK S.rk) (a : Mix S.V L I ℓ) (z : Valid S.Q lam S.graph ℓ) (c : Case) :
    votes S.rk c S.Q lam S.graph Fo o none ℓ = t.ballots c Fo o := by
  have ex : gate S.rk c S.Q lam S.graph o ℓ = gate S.rk c S.Q lam S.G o t.whole := by
    cases o with
    | none => rfl
    | some R => simp only [gate,t.outer_after h r a z (k.protect R rfl)]
  unfold ballots votes
  rw [ex,test,test]
  congr 2
  exact congrArg List.prod (List.map_congr_left fun F u =>
    chance_same (k.outer F u).1 (fun R b => t.outer_after h r a z ((k.outer F u).2 R b)))

#print axioms votes_before
#print axioms votes_after
end Template
end FH.RiskF
end

/-
The exact input and output cost of fixing the exterior data. The slope and occupation-volume correction both split, even off integer time planes.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ}

def localE (c : Case) (b : Fin 3 → ℝ) (Q : Box) (lam : Record) (G : Graph)
    (Fl : List Flag) (ℓ : List Ev) := energy c .open_ Q lam G Fl (fixed c.P G b) ℓ

def Surgery.costIn (S : Surgery) (fee : ℝ) :=
  fee + 3*S.charges + 48*((capsOf S.rk S.V S.G).length:ℝ)
def Surgery.costOut (S : Surgery) := 3*(S.charges:ℝ)
def Surgery.cost (S : Surgery) (fee : ℝ) := S.costIn fee + S.costOut

namespace Template
def auxE (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ) (Fo : List Flag) :=
  net S.Q S.graph (displacement S.graph b) + premium Fo +
    c.P.τ*c.P.μ*t.auxO + t.auxP c.Φ + b 2 * (t.auxO - c.P.ν * (S.Q.vol - S.V.vol))

set_option maxHeartbeats 600000 in
theorem delta_before (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (p : t.Seen (events lam S.Q S.G ℓ) (events t.bare S.V S.G I))
    (g : FH.U.PotOkM c.P.ε₀ c.Φ) (hb : n3 b ≤ 1) :
    localE c b S.Q lam S.G Fl ℓ ≤ t.auxE c b Fo + S.costIn fee +
      localE c b S.V t.bare S.G Fi I := by
  have a := p.occ h (chron_so _) (chron_so _)
  change _ = _ + occupation S.V t.bare.wlo _ at a
  have d := (abs_le.1 (p.before h g)).2
  simp only [auxE,localE,energy,fixed,Surgery.costIn]
  rw [a]
  linarith only [d,k.pay,S.net_fee h hb]

set_option maxHeartbeats 600000 in
theorem delta_after (h : S.Valid)
    (p : t.Seen (events lam S.Q S.graph ℓ) (events t.wall S.V Graph.empty I))
    (g : FH.U.PotOkM c.P.ε₀ c.Φ) (Fo : List Flag) (b) :
    t.auxE c b Fo + localE c b S.V t.wall Graph.empty [] I ≤
      S.costOut + localE c b S.Q lam S.graph Fo ℓ := by
  have a := p.occ h (chron_so _) (chron_so _)
  change _ = _ + occupation S.V t.wall.wlo _ at a
  have d := (abs_le.1 (p.after h g)).1
  have n : net S.V Graph.empty (displacement Graph.empty b) = 0 := by simp [net,Graph.empty]
  simp only [auxE,localE,energy,fixed,Surgery.costOut,n,show premium []=0 from rfl]
  rw [a]
  linarith only [d]

#print axioms delta_before
#print axioms delta_after
end Template
end FH.RiskF
end

/-
Pointwise upper and lower weight comparisons with a common exterior factor. No division by a source weight, by the cap-filling mass or by any individual trajectory.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ}

def expE (x : ℝ) := er (Real.exp x)
theorem expE_add (x y : ℝ) : expE (x+y) = expE x * expE y := by
  simp only [expE,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
theorem expE_le {x y : ℝ} (h : x ≤ y) : expE x ≤ expE y :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr h)
theorem expE_lt (x) : expE x ≠ ⊤ := ENNReal.ofReal_ne_top

def kernels (c : Case) (b : Fin 3 → ℝ) (Q : Box) (G : Graph) (ℓ : List Ev) :=
  er (c.g ^ nSrc Q G) * er (ℓ.map (ampL c.P c.g b)).prod
theorem density_on (z : Valid Q lam G ℓ) :
    density rk c b Q lam G Fl o e ℓ =
    kernels c b Q G ℓ * expE (localE c b Q lam G Fl ℓ) * votes rk c Q lam G Fl o e ℓ := by
  unfold density cash
  rw [if_pos z,votes]
  unfold kernels localE expE
  change _ * er (ℓ.map (ampL c.P c.g b)).prod * _ * _ * _ * _ = _
  simp only [mul_assoc]
theorem kernels_mul {JG : Graph} (a : Mix V L I ℓ) (k : nSrc Q G = nSrc Q H + nSrc V JG)
    (c : Case) (b : Fin 3 → ℝ) :
    kernels c b Q G ℓ = kernels c b Q H L * kernels c b V JG I := by
  unfold kernels er
  rw [k,pow_add,ENNReal.ofReal_mul (pow_nonneg (g_nonneg c) _),
    (a.perm.map (ampL c.P c.g b)).prod_eq,List.map_append,List.prod_append,
    ENNReal.ofReal_mul (prod_nn _ (ampL_nn (g_nonneg c)) _)]
  exact mul_mul_mul_comm _ _ _ _

namespace Template
def factor (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ) (Fo : List Flag)
    (o : Option Box) :=
  kernels c b S.Q S.graph L * expE (t.auxE c b Fo) * t.ballots c Fo o

theorem old (t : Template S lam L) (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (a : Mix S.V L I ℓ) (z : Valid S.Q lam S.G ℓ) (d : away S.G ℓ)
    (g : FH.U.PotOkM c.P.ε₀ c.Φ) (hb : n3 b ≤ 1) :
    density S.rk c b S.Q lam S.G Fl o e ℓ ≤
    t.factor c b Fo o * expE (S.costIn fee) *
      density S.rk c b S.V t.bare S.G Fi none e I := by
  obtain ⟨v,p⟩ := t.forward h a z d
  rw [density_on z,density_on v,kernels_mul a (S.src h)]
  refine (mul_le_mul' (mul_le_mul' le_rfl (expE_le (delta_before h k p g hb)))
    (votes_before h k a z p c)).trans_eq ?_
  rw [factor,expE_add,expE_add]
  ac_rfl

theorem new (t : Template S lam L) (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (r : LocalRK S.rk) (a : Mix S.V L I ℓ) (d : away S.graph ℓ)
    (g : FH.U.PotOkM c.P.ε₀ c.Φ) (b) :
    t.factor c b Fo o * density S.rk c b S.V t.wall Graph.empty [] none none I ≤
      expE S.costOut * density S.rk c b S.Q lam S.graph Fo o none ℓ := by
  by_cases u : density S.rk c b S.V t.wall Graph.empty [] none none I = 0
  · rw [u,mul_zero]
    exact zero_le _
  have z := density_valid u
  obtain ⟨v,p⟩ := t.backward h a z d
  have eq : nSrc S.Q S.graph = nSrc S.Q S.graph + nSrc S.V Graph.empty := by
    simp [nSrc,Graph.empty]
  have e₀ : votes S.rk c S.V t.wall Graph.empty [] none none I = 1 := by
    simp [votes,odds,gate,test]
  rw [density_on z,density_on v,kernels_mul a eq,e₀,mul_one,t.votes_after h k r a v c,factor]
  have E := expE_le (delta_after h p g Fo b)
  rw [expE_add,expE_add] at E
  let K := kernels c b S.Q S.graph L * kernels c b S.V Graph.empty I * t.ballots c Fo o
  refine le_trans ?_ ((mul_le_mul_left' E K).trans_eq ?_)
  · exact le_of_eq (by unfold K;ac_rfl)
  · unfold K
    ac_rfl

#print axioms old
#print axioms new
end Template
end FH.RiskF
end

/-
Shuffle the complete lists by the cut. Avoid only a countable set of times in either independent stream, including coincidences between streams.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {L I ℓ : List Ev} {X Y W Z : Pay} {B : Set ℝ}
variable {k n : ℕ} {s : Fin k → ℝ} {e : Fin k → FreeEvent}
variable {t : Fin n → ℝ} {f : Fin n → FreeEvent}

def passes (B : Set ℝ) (ℓ : List Ev) := ∀ y ∈ ℓ, y.1 ∉ B
def outsideP (V : Box) (t : ℝ) (e : FreeEvent) := ¬ inP V t e
def insideM (V : Box) (M : Multiset Ev) := ∀ y ∈ M, ¬outsideP V y.1 y.2
def batch (V : Box) (s : Fin k → ℝ) (e : Fin k → FreeEvent) (X : Pay) (M : Multiset Ev) :=
  FH.HX.Sh.ind (insideM V M) * FH.HX.Sh.up (assign X) (ms s e + M)

theorem lst_pass (h : ∀ i,s i ∉ B) (e) : passes B (lst s e) := by
  intro y hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  exact h i

theorem route (hs : StrictMono s) (ht : StrictMono t)
    (s₀ : ∀ i,s i ∉ B) (t₀ : ∀ i,t i ∉ B ∪ Set.range s)
    (u : ∀ i, outsideP V (s i) (e i)) (w : insideM V (ms t f)) :
    ∃ ℓ, Mix V (lst s e) (lst t f) ℓ ∧ passes B ℓ ∧
      ∀ X : Pay,batch V s e X (ms t f) = X ℓ := by
  have m := nd_join hs ht (fun i j => t₀ i (Or.inr j)) e f
  obtain ⟨N,r,g,y,l⟩ := srt_ex m
  let A := lst r g
  have a : (A : Multiset Ev) = ms s e + ms t f := (ms_list r g).symm.trans l
  have d : Srt A := srt_ofFn _ y
  have c := (ms_forall (p:=outsideP V)).2 u
  unfold outsideP at c
  have w' : ∀ x ∈ ms t f, ¬¬ inP V x.1 x.2 := w
  have o : lst s e = A.filter fun y => ¬ inP V y.1 y.2 := by
    refine srt_uniq (srt_ofFn _ hs) (d.filter _) ?_
    rw [← ms_list,← Multiset.filter_coe,a,Multiset.filter_add,
      Multiset.filter_eq_self.2 c,Multiset.filter_eq_nil.2 w',add_zero]
  have i : lst t f = part V A := by
    refine srt_uniq (srt_ofFn _ ht) (d.filter _) ?_
    unfold part
    rw [← ms_list,← Multiset.filter_coe,a,Multiset.filter_add,
      Multiset.filter_eq_nil.2 c,zero_add]
    exact (Multiset.filter_eq_self.2 (fun x hx => not_not.1 (w x hx))).symm
  refine ⟨A,⟨d,o,i⟩,?_,?_⟩
  · intro x hx
    have b : x ∈ (A : Multiset Ev) := hx
    rw [a] at b
    rcases Multiset.mem_add.1 b with b|b
    · exact (ms_forall (p:=fun t _ => t ∉ B)).2 s₀ _ b
    exact (ms_forall (p:=fun t _ => t ∉ B)).2 (fun j z => t₀ j (Or.inl z)) _ b
  intro X
  rw [batch,ind_t w,one_mul,← a,sorted d]

theorem inside_of_valid {G : Graph} {lam} (z : Valid V lam G (lst t f))
    (a : t ∈ Sx V.t0 V.t1 n) : insideM V (ms t f) := by
  intro y hy c
  rw [ms_list] at hy
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (show y ∈ lst t f from hy)
  apply c
  refine ⟨?_,a.2 i⟩
  have b : (f i).ok V.sites := z.1 (t i,f i) (List.mem_ofFn.2 ⟨i,rfl⟩)
  intro q hq
  change q ∈ (f i).units at hq
  cases k : f i with
  | pin =>
    rw [k] at hq b
    rw [List.mem_singleton.1 hq]
    exact b.1
  | move =>
    rw [k] at hq b
    rcases List.mem_cons.1 hq with rfl|h
    · exact b.1
    rw [List.mem_singleton.1 h]
    exact b.2.1

#print axioms route
#print axioms inside_of_valid
end FH.RiskF
end

/-
Conditional comparison without measurable selection. Only the two parent densities need to be measurable jointly in their times. The inner kernels are chosen after fixing the exterior list.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {L I ℓ : List Ev} {X Y W Z : Pay} {B : Set ℝ}
variable {k n : ℕ} {s : Fin k → ℝ} {e : Fin k → FreeEvent}
variable {t : Fin n → ℝ} {f : Fin n → FreeEvent}

def Relay (V : Box) (B : Set ℝ) (X Y : Pay) :=
  ∀ L, passes B L → (∀ I ℓ, Mix V L I ℓ → passes B ℓ → X ℓ=0) ∨
    ∃ W Z : Pay, mass V W ≤ mass V Z ∧
      (∀ n (t : Fin n → ℝ) (f : Fin n → FreeEvent), t ∈ Sx V.t0 V.t1 n →
        Z (lst t f) ≠ 0 → insideM V (ms t f)) ∧
      ∀ I ℓ, Mix V L I ℓ → passes B ℓ → X ℓ ≤ W I ∧ Z I ≤ Y ℓ

theorem restrict_J {D : Multiset Ev → ℝ≥0∞} (p : Q.t0 ≤ V.t0) (q : V.t1 ≤ Q.t1) :
    J V.t0 V.t1 D ≤ J Q.t0 Q.t1 D :=
  ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun _ =>
    lintegral_mono_set (fun _ a => ⟨a.1,fun i =>
      ⟨p.trans_lt (a.2 i).1,(a.2 i).2.trans_le q⟩⟩)

theorem relay_at (h : Relay V B X Y) (b : B.Countable)
    (p : Q.t0 ≤ V.t0) (q : V.t1 ≤ Q.t1)
    (hs : s ∈ Sx Q.t0 Q.t1 k) (m : ∀ i,s i ∉ B) (c : ∀ i,outsideP V (s i) (e i)) :
    J Q.t0 Q.t1 (batch V s e X) ≤ J Q.t0 Q.t1 (batch V s e Y) := by
  have u := b.union (Set.countable_range s)
  rcases h _ (lst_pass m e) with z|⟨W,Z,le,sup,k⟩
  · refine J_le u fun n t f ht d => ?_
    by_cases a : insideM V (ms t f)
    · obtain ⟨ℓ,r,w,eq⟩ := route hs.1 ht.1 m d c a
      rw [eq,z _ ℓ r w]
      exact zero_le _
    rw [batch,ind_f a,zero_mul]
    exact zero_le _
  refine le_trans ?_ (le.trans (le_trans ?_ (restrict_J p q)))
  · refine le_trans ?_ (J_window p q (p:=inP V) (fun _ _ a => a.2) (FH.HX.Sh.up (assign W)))
    refine J_le u fun n t f ht d => ?_
    by_cases a : insideM V (ms t f)
    · obtain ⟨ℓ,r,w,eq⟩ := route hs.1 ht.1 m d c a
      have i : ∀ y ∈ ms t f, inP V y.1 y.2 := fun y hy => not_not.1 (a y hy)
      rw [eq,ind_t i,one_mul,up_eq _ _ ht.1]
      exact (k _ _ r w).1
    rw [batch,ind_f a,zero_mul]
    exact zero_le _
  refine J_le u fun n t f ht d => ?_
  rw [up_eq _ _ ht.1]
  change Z (lst t f) ≤ _
  by_cases a : Z (lst t f) = 0
  · exact a.trans_le (zero_le _)
  obtain ⟨ℓ,r,w,eq⟩ := route hs.1 ht.1 m d c (sup n t f ht a)
  rw [eq]
  exact (k _ _ r w).2

theorem transfer (h : Relay V B X Y) (b : B.Countable)
    (p : Q.t0 ≤ V.t0) (q : V.t1 ≤ Q.t1)
    (mx : Borel X) (my : Borel Y) : mass Q X ≤ mass Q Y := by
  have a (f : FreeEvent) : MeasurableSet {t|outsideP V t f} := (inP_meas V f).compl
  rw [mass,mass,shuffleT (up_meas (assign X) mx) _ _ a,shuffleT (up_meas (assign Y) my) _ _ a]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e => ?_
  refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ n)).2
    ((ne_ae' b).mono fun s m hs => ?_))
  by_cases c : ∀ i,outsideP V (s i) (e i)
  · exact mul_le_mul' le_rfl (relay_at h b p q hs m c)
  rw [ind_f c,zero_mul,zero_mul]

#print axioms transfer
end FH.RiskF
end

/-
Apply a local comparison of admitted child kernels to a fixed exterior class. Exponential charges are removed algebraically, without cancellation of a zero density.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ}
variable {q : ℝ≥0∞}

theorem mass_mul (Q) (a : ℝ≥0∞) {X : Pay} (h : Borel X) :
    mass Q (fun ℓ => a * X ℓ) = a * mass Q X := by
  rw [mass_eq,mass_eq,← ENNReal.tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.tsum_mul_left]
  exact tsum_congr fun g => lintegral_const_mul _ (h k g)

theorem mass_mono (Q) {X Y : Pay} (h : ∀ ℓ, X ℓ ≤ Y ℓ) : mass Q X ≤ mass Q Y := by
  rw [mass_eq,mass_eq]
  exact ENNReal.tsum_le_tsum fun _ => ENNReal.tsum_le_tsum fun _ => lintegral_mono fun _ => h _

def Contract (S : Surgery) (c : Case) (b : Fin 3 → ℝ) (Fi : List Flag)
    (e : Option Flag) (fee : ℝ) (q : ℝ≥0∞) :=
  ∀ r : Record, Admitted c.P c.H S.V r → r.caps.Perm (capsOf S.rk S.V S.G) →
    Zw S.rk c.P c.g b c.Φ .open_ S.V r S.G c.H Fi
       (Template.request S.rk c S.V r S.G e) ≤
      q * expE (-S.cost fee) * Zo c.P c.g b c.Φ .open_ S.V r

namespace Template
def weight (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ)
    (Fo : List Flag) (o : Option Box) (fee : ℝ) :=
  t.factor c b Fo o * expE (S.costIn fee)

def oldPay (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ)
    (Fi Fo : List Flag) (o : Option Box) (e : Option Flag) (fee : ℝ) : Pay :=
  fun ℓ => t.weight c b Fo o fee * density S.rk c b S.V t.bare S.G Fi none e ℓ

def newPay (t : Template S lam L) (c : Case) (b : Fin 3 → ℝ)
    (Fo : List Flag) (o : Option Box) (fee : ℝ) (q : ℝ≥0∞) : Pay :=
  fun ℓ => (t.weight c b Fo o fee * (q * expE (-S.cost fee))) *
    density S.rk c b S.V t.wall Graph.empty [] none none ℓ

theorem price (m : FH.U.MeasOk S.rk) (g : FH.U.PotOkM c.P.ε₀ c.Φ)
    (a : Admitted c.P c.H S.V t.wall) (h : Contract S c b Fi e fee q) (Fo o) :
    mass S.V (t.oldPay c b Fi Fo o e fee) ≤ mass S.V (t.newPay c b Fo o fee q) := by
  have u := density_borel m t.simple g (o:=none) (by simp) S.G S.V Fi e b
  have y := empty_borel g S.rk b S.V t.wall
  unfold oldPay newPay
  rw [mass_mul _ _ u,mass_mul _ _ y,mul_assoc (t.weight ..)]
  refine mul_le_mul' le_rfl ?_
  rw [← tally,← tally,t.child,empty_tally]
  exact h _ a (t.caps ▸ List.Perm.refl _)

theorem support {k : ℕ} {ts : Fin k → ℝ} {f : Fin k → FreeEvent}
    (a : ts ∈ Sx S.V.t0 S.V.t1 k) (u : t.newPay c b Fo o fee q (lst ts f) ≠ 0) :
    insideM S.V (ms ts f) := by
  have d : density S.rk c b S.V t.wall Graph.empty [] none none (lst ts f) ≠ 0 :=
    fun z => u (by rw [newPay,z,mul_zero])
  exact inside_of_valid (density_valid d) a

theorem rebate (x y : ℝ≥0∞) (p d : ℝ) :
    (x * expE p * (q * expE (-(p+d)))) * y = (q * expE (-d)) * (x * y) := by
  have e : expE p * expE (-(p+d)) = expE (-d) := by rw [← expE_add];congr 1;ring
  rw [← e]
  ac_rfl

theorem new_le (t : Template S lam L) (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (r : LocalRK S.rk) (a : Mix S.V L I ℓ) (d : away S.graph ℓ)
    (g : FH.U.PotOkM c.P.ε₀ c.Φ) (b q) :
    t.newPay c b Fo o fee q I ≤ q * density S.rk c b S.Q lam S.graph Fo o none ℓ := by
  rw [newPay,weight,Surgery.cost,rebate]
  refine (mul_le_mul_left' (t.new h k r a d g b) _).trans_eq ?_
  rw [mul_assoc,← mul_assoc (expE _),← expE_add,neg_add_cancel]
  simp [expE]

#print axioms new_le
#print axioms price
end Template
end FH.RiskF
end

/-
The full conditional replacement theorem. The event cost in the parent is bounded by the mass of the recut graph under the same outer admission test, with no loss from conditioning.
-/
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskF
open FH FH.T FH.T.U FH.F8 FH.QG.SH.MF

open Classical
open FH.HX.Cu FH.R4
open FH.HX.Sh hiding tmE
variable {Q V : Box} {l m n : List Timed} {x : Site} {t : ℝ}
variable {u w y v a : Word}
variable {L I ℓ ℓ' J : List Ev} {G H : Graph} {lam : Record} {rk : RankRule}
variable {S : Surgery} {P : Params} {A : ℝ≥0∞}
variable {Fl Fi Fo : List Flag} {ε : ℝ} {b : Fin 3 → ℝ} {R : Box}
variable {c : Case} {o : Option Box} {e : Option Flag}
variable {t : Template S lam L} {fee : ℝ}
variable {q : ℝ≥0∞}

namespace Surgery
def exceptional (S : Surgery) :=
  {S.V.t1} ∪ (Set.range fun i => (S.G.node i).time) ∪
    (Set.range fun i => (S.graph.node i).time)

theorem tiny (S : Surgery) : S.exceptional.Countable :=
  ((Set.countable_singleton _).union (Set.countable_range _)).union (Set.countable_range _)

def input (S : Surgery) (c : Case) (b : Fin 3 → ℝ) (lam : Record) (Fl : List Flag)
    (o : Option Box) (e : Option Flag) : Pay := fun ℓ =>
  density S.rk c b S.Q lam S.G Fl o e ℓ * gate S.rk c S.Q lam S.G (some S.V) ℓ

theorem positive (u : S.input c b lam Fl o e ℓ ≠ 0) :
    FH.QG.SH.MF.Valid S.Q lam S.G ℓ ∧ Admitted c.P c.H S.V (trialRec S.rk S.Q lam S.G ℓ S.V) := by
  refine ⟨density_valid (fun z => u (by rw [input,z,zero_mul])),?_⟩
  by_contra n
  exact u (by simp [input,gate,n])

theorem relay (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (m : FH.U.MeasOk S.rk) (g : FH.U.PotOkM c.P.ε₀ c.Φ) (hb : n3 b ≤ 1)
    (r : LocalRK S.rk) (w : Clear S.V lam S.G) (z : Contract S c b Fi e fee q) :
    Relay S.V S.exceptional (S.input c b lam Fl o e)
      (fun ℓ => q * density S.rk c b S.Q lam S.graph Fo o none ℓ) := by
  intro L _
  by_cases a : ∀ I ℓ, Mix S.V L I ℓ → passes S.exceptional ℓ → S.input c b lam Fl o e ℓ = 0
  · exact Or.inl a
  push_neg at a
  obtain ⟨I,ℓ,p,d,u⟩ := a
  have j := positive u
  let t : Template S lam L := ⟨I,ℓ,p,j.1,w,w.still (fun y hy i =>
    d y hy (Or.inl (Or.inl (Set.mem_singleton_iff.2 i)))) _⟩
  have adm : Admitted c.P c.H S.V t.wall := t.witness ▸ j.2
  refine Or.inr ⟨t.oldPay c b Fi Fo o e fee,t.newPay c b Fo o fee q,
    Template.price m g adm z Fo o,fun _ _ _ a y => Template.support a y,?_⟩
  intro J ℓ' n d'
  have p₁ : away S.G ℓ' := fun y hy v i => d' y hy (Or.inl (Or.inr ⟨v,i.symm⟩))
  have p₂ : away S.graph ℓ' := fun y hy v i => d' y hy (Or.inr ⟨v,i.symm⟩)
  refine ⟨?_,t.new_le h k r n p₂ g b q⟩
  by_cases j' : S.input c b lam Fl o e ℓ' = 0
  · exact j'.trans_le (zero_le _)
  have y := positive j'
  simp only [input,gate,if_pos y.2,mul_one]
  exact t.old h k n y.1 p₁ g hb

theorem replace_inner (h : S.Valid) (k : Allocate S.V Fl Fi Fo o e fee)
    (m : FH.U.MeasOk S.rk) (g : FH.U.PotOkM c.P.ε₀ c.Φ) (hb : n3 b ≤ 1)
    (r : LocalRK S.rk) (w : Clear S.V lam S.G) (z : Contract S c b Fi e fee q)
    (p : plain lam) (vo : ∀ R ∈ o,Visit R) (v : Visit S.V) :
    mass S.Q (S.input c b lam Fl o e) ≤ q * tally S.rk c b S.Q lam S.graph Fo o none := by
  have i : Borel (S.input c b lam Fl o e) := by
    intro n f
    exact (density_borel m p g vo S.G S.Q Fl e b n f).mul
      (gate_borel m p S.G S.Q c (o:=some S.V) (by simpa using v) n f)
  have y := density_borel m p g vo S.graph S.Q Fo none b
  rw [tally,← mass_mul _ _ y]
  exact transfer (relay h k m g hb r w z) S.tiny h.sub.2.1 h.sub.2.2 i
    (fun n f => measurable_const.mul (y n f))

#print axioms replace_inner
end Surgery
end FH.RiskF
end

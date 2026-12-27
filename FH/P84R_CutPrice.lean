/-
The two single-cube prices for the torus, from the local estimates at the
charge Λ. Labels of edges and coefficients of flags are free: a change of them
is a scalar, moved into the bill.
-/
import FH.P84R_Prepare
import FH.P84T_FlagStep
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84R
set_option linter.unusedSectionVars false
attribute [local irreducible] FHG.cps
open FH Classical FH.T FH.T.U FH.F8 FH.QG.SH.MF FH.RiskF FH.HX.Cu FH.RiskC
open FHG (Fix3 Par Thr Model Fld)
open P84T (relabel LocalPrice premiumT fullCharge ask chargesT)

variable {P : Params} {H : ℝ≥0∞} {g t : ℝ} {y : Fld} {Φ : FHG.MPot} {Q : Box}
  {G : FHG.Graph} {Fi : List FHG.Flag} {e : Option FHG.Flag} {z : ℝ≥0∞} {r : Record}

def unit (F : FHG.Flag) : FHG.Flag := { F with rho := 1 }

theorem unit_prob (F : FHG.Flag) (h : FHG.MHist) :
    (unit F).prob P84T.actual P H h = F.prob P84T.actual P H h := rfl

theorem relabel_prob (F : FHG.Flag) (l : FreeList) :
    F.prob P84T.actual P H ⟨Q,r,relabel t G,l,false⟩ =
      F.prob P84T.actual P H ⟨Q,r,G,l,false⟩ := by
  have k : FHG.candRec P84T.actual ⟨Q,r,relabel t G,l,false⟩ =
      FHG.candRec P84T.actual ⟨Q,r,G,l,false⟩ := by
    funext R
    unfold FHG.candRec
    dsimp only
    rw [P84T.relabel_caps]
    rfl
  unfold FHG.Flag.prob
  rw [k]

/-- the scalar by which free labels and coefficients enter -/
def shift (t : ℝ) (Q : Box) (G : FHG.Graph) (Fi : List FHG.Flag) : ℝ :=
  -fullCharge Q G + t*FHG.nFull Q G + premiumT Fi - premiumT (Fi.map unit)

theorem flat (t : ℝ) (Q : Box) (G : FHG.Graph) :
    fullCharge Q (relabel t G) = t * FHG.nFull Q G := by
  unfold fullCharge FHG.nFull
  change (∑ e : Fin G.E, if FHG.Full Q G e then t else 0) = _
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  ring

theorem weight_form (G : FHG.Graph) (Fi : List FHG.Flag) (f : FreeList → ℝ≥0∞) :
    FHG.Zw P84T.actual P g y.vec Φ .open_ Q r G H Fi f =
      expE (-fullCharge Q G + premiumT Fi) * FHG.ZG P g y.vec Φ .open_ Q r G
        (fun l => (Fi.map fun F => F.prob P84T.actual P H ⟨Q,r,G,l,false⟩).prod * f l) := by
  unfold FHG.Zw
  exact congrArg₂ (· * ·) rfl rfl

theorem kernel_relabel (G : FHG.Graph) (f : FreeList → ℝ≥0∞) :
    FHG.ZG P g y.vec Φ .open_ Q r (relabel t G) f = FHG.ZG P g y.vec Φ .open_ Q r G f := by
  have a : FHG.nSrc Q (relabel t G) = FHG.nSrc Q G := rfl
  have b : FHG.edgeX Q 1 (relabel t G) (fun _ => y.vec) = FHG.edgeX Q 1 G fun _ => y.vec := rfl
  have c : (relabel t G).marks = G.marks := rfl
  have e : FHG.presG Q r (relabel t G) = FHG.presG Q r G := rfl
  unfold FHG.ZG
  rw [a,b,c,e]

theorem weight_shift (f : FreeList → ℝ≥0∞) :
    FHG.Zw P84T.actual P g y.vec Φ .open_ Q r G H Fi f =
      expE (shift t Q G Fi) *
        FHG.Zw P84T.actual P g y.vec Φ .open_ Q r (relabel t G) H (Fi.map unit) f := by
  rw [weight_form,weight_form,← mul_assoc,← expE_add,flat,kernel_relabel]
  have a : (fun l => ((Fi.map unit).map fun F =>
      F.prob P84T.actual P H ⟨Q,r,relabel t G,l,false⟩).prod * f l) =
      fun l => (Fi.map fun F => F.prob P84T.actual P H ⟨Q,r,G,l,false⟩).prod * f l := by
    funext l
    rw [List.map_map]
    refine congrArg (fun z : List ℝ≥0∞ => z.prod * f l) (List.map_congr_left fun F _ => ?_)
    exact (relabel_prob (unit F) l).trans (unit_prob F _)
  have k : -fullCharge Q G + premiumT Fi =
      shift t Q G Fi + (-(t * FHG.nFull Q G) + premiumT (Fi.map unit)) := by
    unfold shift
    ring
  rw [a,k]

theorem free_labels (h : LocalPrice P H g y Φ Q (relabel t G) (Fi.map unit) e z) :
    LocalPrice P H g y Φ Q G Fi e (expE (shift t Q G Fi) * z) := by
  intro r a p
  rw [weight_shift (t:=t),mul_assoc]
  refine mul_le_mul_left' ?_ _
  have k := h r a (by rwa [P84T.relabel_caps])
  have a : ask P H Q r G e = ask P H Q r (relabel t G) e := by
    funext l
    cases e with
    | none => rfl
    | some F => exact (relabel_prob F l).symm
  rw [a]
  exact k

theorem relabel_graph (h : FHGR.U.GraphOk Q G) : FHGR.U.GraphOk Q (relabel t G) := by
  exact ⟨⟨h.lab,h.kind,h.ends,h.src,h.inc,h.cap,h.dist,h.rule⟩,h.noiso,h.base,h.hist⟩

variable [FHGR.U.Item3] {M : Model} {F : Fix3} {q : Par} {μ m Cs u : ℝ} {b L : ℕ}

theorem graph_old (h : FHGR.U.GraphOk Q G) : FH.U.GraphOk Q (tG G) :=
  (FH.T.U.graphOk_iff _ _).1 h

omit [FHGR.U.Item3] in
theorem case_rate : (actualCase M F q μ m b L).g = 0 := by
  simp [actualCase,currentCase,Case.g,gOf,FHGR.Hof]
omit [FHGR.U.Item3] in
theorem case_price : (actualCase M F q μ m b L).H = ⊤ := by
  simp [actualCase,currentCase,FHGR.Hof]
omit [FHGR.U.Item3] in
theorem no_skew (l : FreeList) : FHG.skewF Fld.zero l = 1 := by
  simp [FHG.skewF,Fld.zero,FHG.er]
omit [FHGR.U.Item3] in
theorem no_field : Fld.zero.vec = 0 := by
  funext i
  fin_cases i <;> simp [Fld.zero,Fld.vec]

/-- old and new local weights at rate and field zero -/
theorem local_old {q' : ℝ≥0∞}
    (h : ∀ lam : Record, Admitted P ⊤ Q lam → lam.caps.Perm (FH.capsOf rank Q (tG G)) →
      FH.Zw rank P 0 0 Φ .open_ Q lam (tG G) ⊤ (Fi.map tF)
        (fun l => ask P ⊤ Q lam G e l) ≤ q' * FH.Zo P 0 0 Φ .open_ Q lam) :
    LocalPrice P ⊤ 0 Fld.zero Φ Q G Fi e q' := by
  intro r a p
  have k := h r a (by rwa [capsOf_eq])
  have o := zoF_eq P 0 0 Φ .open_ Q r (fun _ => 1)
  have n := zw_eq rank P 0 0 Φ .open_ Q r G ⊤ Fi (fun l => ask P ⊤ Q r G e l)
  change FH.Zw rank P 0 0 Φ .open_ Q r (tG G) ⊤ (Fi.map tF) _ = _ at n
  change FH.ZoF P 0 0 Φ .open_ Q r (fun _ => 1) = _ at o
  rw [n] at k
  unfold FH.Zo at k
  rw [o] at k
  have z : FHG.skewF Fld.zero = fun _ => 1 := funext no_skew
  rw [no_field,z]
  simp only [one_mul]
  exact k

variable {F₀ : FHG.Flag}
local notation "cc" => actualCase M F q μ m b L

/-- the regular price at charge Λ -/
theorem regular_price (h : RiskC.Fund rank F Cs F.X.C4 cc) (lo : 3/2*q.Df ≤ u)
    (hi : u ≤ radius b L F.X.P₀.K) (k : Q.IsCube) (s : Q.s = u)
    (gr : FHGR.U.GraphOk Q G) (f : FHG.FlagsOk (FHG.prm M F q μ m) q.r₀ u Q (Fi.map unit))
    (law : ∑' ph, F₀.law ph = 1) (deep : Q.deep F₀.x (F.X.d*u))
    (r₀ : (F.X.P₀.B:ℝ) ≤ F₀.r) (r₁ : F.X.P₀.K*F₀.r ≤ u) (r₂ : u ≤ 2*F.X.P₀.K^2*F₀.r) :
    LocalPrice (FHG.prm M F q μ m) ⊤ 0 Fld.zero (FHG.Pref M F q μ L) Q G Fi (some F₀)
      (expE (shift q.Λ Q G Fi) * expE (RiskC.loss cc u)) := by
  refine free_labels (local_old fun lam a p => ?_)
  have w := h.regular u lo hi Q lam .open_ (tG (relabel q.Λ G)) ((Fi.map unit).map tF) (tF F₀)
    k s (by rw [case_price]; exact a) p trivial (graph_old (relabel_graph gr)) (fun _ => le_rfl)
    ((flagsOk_iff _ _ _ _ _).1 f) ⟨law,deep,r₀,r₁,r₂⟩
  rw [case_rate,case_price] at w
  refine le_trans (le_of_eq ?_) w
  refine congrArg _ (funext fun l => ?_)
  exact (prob_eq rank _ _ F₀ ⟨Q,lam,relabel q.Λ G,l,false⟩).symm

/-- the bill of a cut, both ways, is below the old cost -/
def surgery (Q : Box) (G : FHG.Graph) : Surgery := ⟨Q,Q,tG G,rank,0⟩

theorem fee_cost {d J : ℕ} {G₀ : FHG.Graph} (A : P84T.Fold d J G₀) (W : P84T.Window G₀) (l : ℝ) :
    6*chargesT A W Q + l ≤ (surgery Q (relabel q.Λ (P84T.Cut.localG A W))).cost l := by
  have e : (FH.capsOf rank Q (tG (relabel q.Λ (P84T.Cut.localG A W)))).length =
      (FHG.capsOf P84T.actual Q (P84T.Cut.localG A W)).length := by
    rw [capsOf_eq]
    exact congrArg List.length (P84T.relabel_caps _)
  simp only [Surgery.cost,Surgery.costIn,Surgery.costOut,Surgery.charges,surgery]
  rw [e]
  unfold chargesT
  push_cast
  have : (0:ℝ) ≤ (FHG.capsOf P84T.actual Q (P84T.Cut.localG A W)).length := Nat.cast_nonneg _
  linarith

theorem regular_saving {d J : ℕ} {G₀ : FHG.Graph} {A : P84T.Fold d J G₀} {W : P84T.Window G₀}
    (h : RiskC.Fund rank F Cs F.X.C4 cc)
    (a : Admitted (FHG.prm M F q μ m) ⊤ Q r)
    (p : r.caps.Perm (FHG.capsOf P84T.actual Q (P84T.Cut.localG A W)))
    (k : Q.IsCube) (s : Q.s = u) (lo : 3/2*q.Df ≤ u) :
    expE (6*chargesT A W Q + shield F.X.P₀*u^2) * expE (RiskC.loss cc u) ≤ paid u := by
  have g := gap_loss (S:=surgery Q (relabel q.Λ (P84T.Cut.localG A W))) (c:=cc) (lam:=r) (u:=u) h
    (by rw [case_price]; exact a)
    (by change r.caps.Perm (FH.capsOf rank Q (tG _)); rw [capsOf_eq]
        exact p.trans (List.Perm.of_eq (P84T.relabel_caps _).symm)) k s (h.floor_le.trans lo)
  have f := fee_cost (q:=q) (Q:=Q) A W (shield F.X.P₀*u^2+6)
  rw [← expE_add]
  exact expE_le (by linarith)

/-- the terminal price: an edge inside at the last side -/
theorem terminal_price {d J : ℕ} {G₀ : FHG.Graph} {A : P84T.Fold d J G₀} {W : P84T.Window G₀}
    (h : RiskC.Fund rank F Cs F.X.C4 cc) (u₀ : u = 3/2*q.Df)
    (k : Q.IsCube) (s : Q.s = u) (gr : FHGR.U.GraphOk Q (P84T.Cut.localG A W))
    (i : 0 < FHG.nFull Q (P84T.Cut.localG A W)) :
    LocalPrice (FHG.prm M F q μ m) ⊤ 0 Fld.zero (FHG.Pref M F q μ L) Q (P84T.Cut.localG A W) [] none
      (expE (shift q.Λ Q (P84T.Cut.localG A W) []) * (expE (-(6*chargesT A W Q)) * paid u)) := by
  refine free_labels (local_old fun lam a p => ?_)
  let S := surgery Q (relabel q.Λ (P84T.Cut.localG A W))
  obtain ⟨e,i⟩ := Finset.card_pos.mp i
  have i := (Finset.mem_filter.mp i).2
  have i' : FH.Full S.V S.G e := by
    change FH.Full Q (tG (relabel q.Λ (P84T.Cut.localG A W))) e
    exact (full_eq Q (relabel q.Λ (P84T.Cut.localG A W)) e).mpr i
  have a' : Admitted (cc).P (cc).H S.V lam := by rw [case_price]; exact a
  have g : FH.U.GraphOk S.V S.G := graph_old (relabel_graph gr)
  have j := FH.W.capsNear_of h.tools.rank g.toGraphOk g.base a'.2.2.1.2.1 p
  have low := h.enough u (h.floor_le.trans_eq u₀.symm)
  have ul : 1 ≤ S.V.len := by
    change 1 ≤ Q.len
    rw [k.2.2.2,s];linarith [low.low]
  have w := edge_price (c:=cc) g.toGraphOk RiskC.unit (fun i _ => h.charge)
    ⟨e,i',by change q.Λ-1 ≤ q.Λ; linarith⟩ h.stand h.pot ul S.rk lam .open_ (L:=debit cc S.V lam)
    (fun _ _ _ => debited h.pin a' p g.toGraphOk)
  have y := h.terminal _ _ k (s.trans u₀) ⟨a',j⟩
  change _ ≤ FH.Zo _ _ _ _ _ _ _ at y
  have cash := term_cash (S:=S) (c:=cc) (lam:=lam) a' p k s h.σ
    (show 0 ≤ provision F by unfold provision; linarith [shield_nn F.X.P₀]) low u₀.le h.lam
  have fee := fee_cost (q:=q) (Q:=Q) A W (provision F*u^2)
  have pro : 0 ≤ provision F*u^2 := mul_nonneg
    (by unfold provision; linarith [shield_nn F.X.P₀]) (sq_nonneg u)
  have w' := FH.K.up_iff.mp w
  change FH.Zw rank _ _ _ _ _ _ _ _ _ [] _ ≤ expE _ at w'
  rw [case_rate,case_price] at w'
  rw [case_rate] at y
  refine w'.trans (le_trans ?_ (mul_le_mul_left' y _))
  change _ ≤ expE _ * expE (-(u^2)) * expE _
  rw [← expE_add,← expE_add]
  refine expE_le ?_
  have u1 : ((cc).Df) = q.Df := rfl
  rw [u1,← u₀]
  change (_:ℝ) ≤ -(u^2) + - S.cost _ + (-(F.X.C4 * _) - _) at cash
  have d₁ : debit cc S.V lam = debit cc Q lam := rfl
  have fee' : _ ≤ S.cost (provision F*u^2) := fee
  rw [d₁] at cash ⊢
  linarith

#print axioms regular_price
#print axioms regular_saving
#print axioms terminal_price
end FH.P84R

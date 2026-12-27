/-
The regular terms of the edge step: no old flag is left, every trial scale
above `3D_f/2` is contracted by (Fa) and rejoined.
-/
import FH.P84T_Local
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.RiskF (expE)
open FH.P84R (expW paid)
open FH.P84A (Offset shiftT)
open FHG (Fld Fix3 Par Model prm Hof)
open FHGR.U (Adm3 Loc7)
namespace Arena

theorem shift_none (d J : ℕ) (R : Box) : shiftT d J 0 R = R := by
  have a : P84A.spaceT d 0 = 0 := by simp [P84A.spaceT]
  have b : P84A.clockT J 0 = 0 := by simp [P84A.clockT]
  change RiskH.Translate.shift (P84A.spaceT d 0) (P84A.clockT J 0) R = R
  rw [a,b,zero_shift]

variable {c : Arena} {x : V3} {u : ℝ} {Q : Box} {F : FHG.Flag}

/-- the extra flag at the centre of a cut is read inside the cut -/
theorem centre_nested (p : Opened c x u Q) (hx : F.x = x) (lo : 1024 ≤ F.r)
    (hi : 256*F.r ≤ u) : Nested c.d c.J Q 0 F := by
  have w := p.width
  have s : Sized c.d c.J F := ⟨hx ▸ p.center,lo,by linarith,p.period⟩
  refine ⟨s,fun R q => q.inner s.lo s.dom s.hi s.per,fun R q => ?_⟩
  rw [shift_none]
  obtain ⟨ph,t,v,ht,hv,rfl⟩ := q
  have f := RiskF.fits ph F.x (lo.trans ht.1) hv
  refine (f.margin (d:=u/20) (hx ▸ p.fit.deep) ?_).nest
  linarith [ht.2,p.fit.low]

theorem no_share (Q : Box) (d J : ℕ) : Share d J Q [] [] [] :=
  ⟨by simp,by simp,by simp⟩

/-- the weight of a graph without flags, after undoing the charges -/
def owed (Λ : ℝ) (G : FHG.Graph) : ℝ := -((Λ+1)*G.E)

/-- what the edge step uses of the actual setting -/
structure Edges [FHGR.U.Item3] (c : Arena) (M : Model) (X : Fix3) (q : Par) (μ m g : ℝ) (k : ℕ) (y : Fld)
    (ε Cs C4 D R : ℝ) : Prop where
  adm : Adm3 X
  eP : c.P = prm M X q μ m
  eH : c.H = Hof g
  eg : c.g = g
  ey : c.y = y
  eΦ : c.Φ = M.pref X q μ k y g
  none_ : c.Fl = []
  cost : c.cost = owed q.Λ c.G
  charge : ∀ i, (c.G.edge i).charge = q.Λ+1-3*|y.vec 2|
  even : Even c.d
  rate : 0 ≤ g
  loose : Loose c.Φ
  pot : Soft ε c.Φ
  meas : K.PMeas c.Φ
  eB : 1024 ≤ X.X.P₀.B
  lo : 3/2*q.Df ≤ D
  hi : 8*R ≤ c.d
  per : c.d ≤ c.J
  slack : ∀ u, D ≤ u → u ≤ R → 3*|y.vec 2| ≤ u^(-X.X.P₀.δ)
  cash : ∀ u, D ≤ u → u ≤ R → RiskF.Budget X.X.P₀ Cs C4 1000 u

variable [FHGR.U.Item3] {M : Model} {X : Fix3} {q : Par} {μ m g Clow C' ε Cs C4 D R : ℝ}
  {k : ℕ} {y : Fld} {B : ℝ≥0∞}

theorem edge_regular (h : Edges c M X q μ m g k y ε Cs C4 D R)
    (loc : ∀ u, D ≤ u → u ≤ R → Loc7 actual M X q Clow C' μ m k y g u) (dom : FH.P84R.Dom c.d c.J x)
    (ih : ∀ u Q, D ≤ u → u ≤ R → ∀ p : Opened c x u Q,
      (p.remainder [] (owed q.Λ p.valid.toCut.after.graph)).total none ≤ B) :
    c.Regular x D R B := by
  intro F hx law b lo hi
  have xo := h.adm.x
  have pK : (c.P.K:ℝ) = X.X.P₀.K := by rw [h.eP]; rfl
  have pB : (c.P.B:ℝ) = X.X.P₀.B := by rw [h.eP]; rfl
  have K0 : (256:ℝ) ≤ X.X.P₀.K := by exact_mod_cast xo.kk.2.1
  rw [pB] at b
  rw [pK] at lo hi ⊢
  have r0 : 1024 ≤ F.r := le_trans (by exact_mod_cast h.eB) b
  set u := (X.X.P₀.K:ℝ)*F.r with hu
  have ur : 256*F.r ≤ u := mul_le_mul_of_nonneg_right K0 (by linarith)
  refine opened_exit dom (by linarith) (by linarith [h.hi]) h.per fun Q p => ?_
  have gr : FHGR.U.GraphOk Q (c.localGraph x u) := c.A.graph_ok _ p.valid.toCut.cover
  have near := caps_near (Q:=Q) (prm M X q μ m) (Hof g) gr
  have ch : ∀ i, ((c.localGraph x u).edge i).charge = q.Λ+1-3*|y.vec 2| := fun _ => h.charge _
  have price := price_flag (loc u lo hi) p.fit.cube p.fit.side (h.lo.trans lo) gr
    (fun i => by rw [ch]; linarith [h.slack u lo hi])
    (Fi:=[]) (e:=F) ⟨by simp,by simp,List.Pairwise.nil,by simp,by simp⟩ law
    (by
      intro z hz
      refine p.fit.deep (RiskF.spot_mono ?_ (hx ▸ hz))
      have := mul_le_mul_of_nonneg_right xo.dd.2 (show 0 ≤ u by linarith)
      linarith) b le_rfl
    (by have : 0 ≤ (X.X.P₀.K:ℝ)*F.r := by positivity
        nlinarith) near
  by_cases ex : ∃ r : Record, Admitted c.P c.H Q r ∧
      r.caps.Perm (FHG.capsOf actual Q (c.localGraph x u))
  · obtain ⟨r,ad,pr⟩ := ex
    have cut := p.valid.toCut.count
    change _ + FHG.nFull Q (c.localGraph x u) = c.G.E at cut
    have cutR : (p.valid.toCut.after.graph.E:ℝ) + FHG.nFull Q (c.localGraph x u) = c.G.E := by
      exact_mod_cast cut
    have pr' : Priced p (some F) [] [] (owed q.Λ p.valid.toCut.after.graph)
        (6*chargesT c.A (c.window x u) Q)
        (expE (-(1/2*u^(-X.X.P₀.δ)*TT (prm M X q μ m) (Hof g) u))) := by
      refine ⟨P84A.centered_of_cube p.local_cut.place p.period p.fit.cube
        (p.fit.side ▸ p.fit.low) (p.fit.side ▸ p.width),
        h.eg ▸ h.rate,h.even,h.loose,by rw [h.none_]; exact no_share _ _ _,?_,?_,?_⟩
      · intro F' hF'
        cases hF'
        exact centre_nested p hx r0 ur
      · rw [flat_charge h.charge,h.cost,h.ey]
        simp only [owed,localFlags,premiumT,List.map_nil,List.sum_nil]
        refine le_of_eq ?_
        rw [← cutR]
        ring
      · rw [h.eP,h.eH,h.eg,h.ey,h.eΦ]
        exact price
    have sv := saving (L:=0) (A:=c.A) (W:=c.window x u) (h.eP ▸ ad) pr p.fit.cube p.fit.side
      (P:=prm M X q μ m) xo.g11.1 (by exact xo.g11.2.1) le_rfl
      (RiskF.budget_same (P₀:=X.X.P₀) (Cs:=Cs) (C4:=C4)
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (by simpa using h.cash u lo hi))
    exact contracted p h.pot h.meas pr' (by
      rw [h.eH] at sv
      simp only [zero_mul,add_zero] at sv
      exact sv) (ih u Q lo hi p)
  · refine (single_zero (e:=some F) Q ?_).trans_le (zero_le _)
    rintro ⟨hh,ad⟩
    exact ex ⟨_,ad,List.Perm.of_eq (record_caps hh _ Q)⟩

/-- The edge step, CONDITIONAL on its two outer terms:
`terminal`, the cut at the side `D` near `3D_f/2` by (B16) and (Ta), and
`screened`, Theorem B.13 on the torus for a flag with radius above `R/K`. -/
theorem edge_step (h : Edges c M X q μ m g k y ε Cs C4 D R)
    (loc : ∀ u, D ≤ u → u ≤ R → Loc7 actual M X q Clow C' μ m k y g u)
    (dom : FH.P84R.Dom c.d c.J x) (l₁ : 1024 ≤ D) (l₂ : (c.P.B:ℝ) ≤ D) (l₃ : D ≤ R)
    (ih : ∀ u Q, D ≤ u → u ≤ R → ∀ p : Opened c x u Q,
      (p.remainder [] (owed q.Λ p.valid.toCut.after.graph)).total none ≤ B)
    (terminal : c.Exit none x D B)
    (screened : ∀ v, D ≤ v → v ≤ R → R < c.P.K*v →
      c.total (some (FH.P84R.fresh x v)) ≤ (7/8)*B) :
    c.total none ≤ B := by
  have K2 : 2 ≤ (c.P.K:ℝ) := by
    have : (256:ℝ) ≤ X.X.P₀.K := by exact_mod_cast h.adm.x.kk.2.1
    rw [h.eP]
    exact le_trans (by norm_num) this
  obtain ⟨v,a,b,e,t⟩ := clearing_edge h.meas K2 (edge_regular h loc dom ih) l₁ l₂ l₃ terminal
  refine t.trans ((add_le_add_left (screened v a b e) _).trans_eq ?_)
  rw [← add_mul,ENNReal.div_add_div_same]
  norm_num
  rw [ENNReal.div_self (by norm_num) (by norm_num),one_mul]

#print axioms edge_step
#print axioms centre_nested
#print axioms edge_regular
end Arena
end P84T

/-
Regular terms and the full step for a flag, with arbitrary other flags.
-/
import FH.P84T_Share
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
attribute [local irreducible] FHG.cps
open FH Classical FH.HX.Cu
open FH.RiskF (expE shield)
open FH.P84R (expW paid fresh)
open FH.P84A (Offset)
open FHG (Fld Fix3 Par Model prm)
open FHGR (Hof)
open FHGR.U (Adm3 Loc7)
namespace Arena

/-- The setting of the induction. The cost undoes the charges and the unit
premium of every flag. -/
structure World [FHGR.U.Item3] (c : Arena) (M : Model) (X : Fix3) (q : Par) (μ m g : ℝ) (k : ℕ) (y : Fld)
    (d J : ℕ) (ε Cs C4 rm D R : ℝ) : Prop where
  adm : Adm3 X
  eP : c.P = prm M X q μ m
  eH : c.H = Hof g
  eg : c.g = g
  ey : c.y = y
  eΦ : c.Φ = M.pref X q μ k y g
  ed : c.d = d
  eJ : c.J = J
  cost : c.cost = owed q.Λ c.G + load c.Fl
  charge : ∀ i, (c.G.edge i).charge = q.Λ+1-3*|y.vec 2|
  flags : FHG.FlagsOkT q.r₀ rm c.d c.J c.Fl
  unit : ∀ F ∈ c.Fl, F.rho = 1
  even : Even c.d
  rate : 0 ≤ g
  loose : Loose c.Φ
  pot : Soft ε c.Φ
  meas : K.PMeas c.Φ
  eB : 1024 ≤ X.X.P₀.B
  r₀ : 1024 ≤ q.r₀
  rm : 8*rm ≤ c.d
  lo : 3/2*q.Df ≤ D
  hi : 8*R ≤ c.d
  per : c.d ≤ c.J
  slack : ∀ u, D ≤ u → u ≤ R → 3*|y.vec 2| ≤ u^(-X.X.P₀.δ)
  cash : ∀ u, D ≤ u → u ≤ R → RiskF.Budget X.X.P₀ Cs C4 (2*shield X.X.P₀+1000) u

variable [FHGR.U.Item3] {c : Arena} {x : V3} {u : ℝ} {Q : Box} {M : Model} {X : Fix3} {q : Par}
  {μ m g Clow C' ε Cs C4 rm D R : ℝ} {k d J : ℕ} {y : Fld} {B : ℝ≥0∞}

/-- the arena left after a cut, and the setting for it -/
def cutTo (p : Opened c x u Q) (Fo : List FHG.Flag) (Λ : ℝ) : Arena :=
  p.remainder Fo (owed Λ p.valid.toCut.after.graph + load Fo)

theorem World.next (h : World c M X q μ m g k y d J ε Cs C4 rm D R) (p : Opened c x u Q)
    {Fo : List FHG.Flag} (s : Fo.Sublist c.Fl) :
    World (cutTo p Fo q.Λ) M X q μ m g k y d J ε Cs C4 rm D R :=
  { h with
    cost := rfl
    charge := fun _ => h.charge _
    flags := ⟨fun F m => h.flags.scale F (s.subset m),fun F m => h.flags.dom F (s.subset m),
      fun F m => h.flags.emb F (s.subset m),h.flags.disj.sublist s,
      fun F m => h.flags.law F (s.subset m)⟩
    unit := fun F m => h.unit F (s.subset m) }

theorem local_load (one : ∀ F ∈ c.Fl, F.rho = 1) (K : ℝ) :
    premiumT (localFlags c.d c.J (nested c.d c.J Q K u c.Fl)) =
      load ((nested c.d c.J Q K u c.Fl).map Prod.snd) := by
  unfold premiumT load localFlags
  rw [List.map_map,List.map_map]
  refine congrArg List.sum (List.map_congr_left fun p m => ?_)
  have i := (close_mem (List.mem_filter.mp m).1).1
  change p.2.rho * p.2.r^(3/2:ℝ) = p.2.r^(3/2:ℝ)
  rw [one _ i,one_mul]

/-- every trial scale from `D` to `R` is contracted, whatever the other flags -/
theorem regular (h : World c M X q μ m g k y d J ε Cs C4 rm D R)
    (loc : ∀ u, D ≤ u → u ≤ R → Loc7 actual M X q Clow C' μ m k y g u)
    (dom : FH.P84R.Dom c.d c.J x)
    (apart : ∀ F ∈ c.Fl, ¬FH.P84R.Near c.d c.J x F.x (16*F.r))
    (ih : ∀ u Q, D ≤ u → u ≤ R → ∀ p : Opened c x u Q, ∀ Fo : List FHG.Flag,
      Fo.Sublist c.Fl → (cutTo p Fo q.Λ).total none ≤ B) :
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
  have u0 : 0 ≤ u := by linarith
  refine opened_exit dom (by linarith) (by linarith [h.hi]) h.per fun Q p => ?_
  have gr : FHGR.U.GraphOk Q (c.localGraph x u) := c.A.graph_ok _ p.valid.toCut.cover
  have near := caps_near (Q:=Q) (prm M X q μ m) (Hof g) gr
  have ch : ∀ i, ((c.localGraph x u).edge i).charge = q.Λ+1-3*|y.vec 2| := fun _ => h.charge _
  let In := nested c.d c.J Q X.X.P₀.K u c.Fl
  let Fo := far c.d c.J Q c.Fl
  have price := price_flag (loc u lo hi) p.fit.cube p.fit.side (h.lo.trans lo) gr
    (fun i => by rw [ch]; linarith [h.slack u lo hi])
    (Fi:=localFlags c.d c.J In) (e:=F)
    (nested_ok (P:=prm M X q μ m) h.flags h.unit u0) law
    (by
      intro z hz
      refine p.fit.deep (RiskF.spot_mono ?_ (hx ▸ hz))
      have := mul_le_mul_of_nonneg_right xo.dd.2 u0
      linarith) b le_rfl
    (by have : 0 ≤ (X.X.P₀.K:ℝ)*F.r := u0
        nlinarith) near
  by_cases ex : ∃ r : Record, Admitted c.P c.H Q r ∧
      r.caps.Perm (FHG.capsOf actual Q (c.localGraph x u))
  · obtain ⟨r,ad,pr⟩ := ex
    have cut := p.valid.toCut.count
    change _ + FHG.nFull Q (c.localGraph x u) = c.G.E at cut
    have cutR : (p.valid.toCut.after.graph.E:ℝ) + FHG.nFull Q (c.localGraph x u) = c.G.E := by
      exact_mod_cast cut
    have lost := dropped_load (P:=X.X.P₀) (by linarith) p.fit h.flags (by linarith [h.r₀]) apart
    have pr' : Priced p (some F) In Fo (owed q.Λ p.valid.toCut.after.graph + load Fo)
        (6*chargesT c.A (c.window x u) Q + shield X.X.P₀*u^2)
        (expE (-(1/2*u^(-X.X.P₀.δ)*TT (prm M X q μ m) (Hof g) u))) := by
      refine ⟨P84A.centered_of_cube p.local_cut.place p.period p.fit.cube
        (p.fit.side ▸ p.fit.low) (p.fit.side ▸ p.width),
        h.eg ▸ h.rate,h.even,h.loose,
        share_flags p.local_cut.place h.flags h.r₀ h.rm h.per,?_,?_,?_⟩
      · intro F' hF'
        cases hF'
        exact centre_nested p hx r0 ur
      · rw [flat_charge h.charge,h.cost,h.ey,local_load h.unit]
        have e := divide_load (d:=c.d) (J:=c.J) (Q:=Q) (K:=X.X.P₀.K) (u:=u) (Fl:=c.Fl)
        have e' : owed q.Λ c.G = owed q.Λ p.valid.toCut.after.graph -
            (q.Λ+1)*FHG.nFull Q (c.localGraph x u) := by
          unfold owed; rw [← cutR]; ring
        rw [e,e']
        have t : ∀ n : ℝ, 3 * |y.vec 2| * n + (q.Λ+1-3*|y.vec 2|)*n = (q.Λ+1)*n := fun n => by ring
        have t' := t (FHG.nFull Q (c.localGraph x u))
        change _ - load (In.map Prod.snd) ≤ _
        linarith
      · rw [h.eP,h.eH,h.eg,h.ey,h.eΦ]
        exact price
    have sv := saving (L:=shield X.X.P₀) (A:=c.A) (W:=c.window x u) (h.eP ▸ ad) pr
      p.fit.cube p.fit.side
      (P:=prm M X q μ m) xo.g11.1 (by exact xo.g11.2.1) (RiskF.shield_nn _)
      (RiskF.budget_same (P₀:=X.X.P₀) (Cs:=Cs) (C4:=C4)
        ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ (h.cash u lo hi))
    rw [h.eH] at sv
    exact contracted p h.pot h.meas pr' sv (ih u Q lo hi p Fo List.filter_sublist)
  · refine (single_zero (e:=some F) Q ?_).trans_le (zero_le _)
    rintro ⟨hh,ad⟩
    exact ex ⟨_,ad,List.Perm.of_eq (record_caps hh _ Q)⟩

#print axioms World.next
#print axioms regular
end Arena
end P84T

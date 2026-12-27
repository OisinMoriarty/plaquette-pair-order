/-
Locality without analytic estimates on excluded histories. This applies
also to arbitrary W chosen by valB, whenever a retained representative
agrees on the support of the term being evaluated.
-/
import FH.Clip_NP_Inset_Cluster
import FH.Inset_Show
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}

theorem raw_data (hv : s.Valid) (hp : s.Period k d J) (hor b : Bool) :
    Mod6 (s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) s.g
      (sees b) (thin s.c (s.A+1)) c5 s.q.R₀ ∧
    FH.R6.In5 (M:=s.M d J hor) (mGB d J) (sees b) s.c (s.c.lam s.q.R₀ 0) 14
      (s.initial d J hor) := by
  have h :
      Mod6 (s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) s.g (sees b) s.c c5 s.q.R₀ ∧
      FH.R6.In5 (M:=s.M d J hor) (mGB d J) (sees b) s.c (s.c.lam s.q.R₀ 0) 14
        (s.initial d J hor) := by
    cases b
    · exact hv.base k d J hor hp
    · exact Weak.start (hv.base k d J hor hp)
  obtain ⟨m,i⟩ := h
  exact ⟨⟨m.rate,m.crude,m.geo,m.bgeo,m.balg,m.bconn,m.den,m.ms,m.loc,m.gx,m.lx,m.mx⟩,i⟩

theorem ctx (hv : s.Valid) (hp : s.Period k d J) (hor b : Bool)
    (prev : ∀ j < k, General.Good s j)
    (ih : Reads (chosen s.g d J) (sees b) (s.S d J hor k).1 (s.S d J hor k).2) :
    Context (M:=s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) (sees b)
      (thin s.c (s.A + 1)) c5 s.q.R₀ (chosen s.g d J) k (s.S d J hor k).1 (s.S d J hor k).2 := by
  have m := (raw_data hv hp hor b).1
  exact ⟨m,(cover _ _ _ _ _).mod m (localK _ _ hor b),localizer _ _ _ b,prior hv hp hor b prev,
    thin_ok hv.hc hv.hA,hv.h1,le_min hp.hd hp.hJ,ih⟩

set_option maxHeartbeats 600000 in
theorem all (hv : s.Valid) (hp : s.Period k d J) (hor b : Bool)
    (prev : ∀ j < k, General.Good s j) :
    Reads (chosen s.g d J) (sees b) (s.S d J hor k).1 (s.S d J hor k).2 := by
  induction k with
  | zero => exact ⟨fun a => a.elim,fun i => from_ok _ ((raw_data hv hp hor b).2.ok i)⟩
  | succ k ih =>
    have h := hp.lower hv (Nat.le_succ k)
    have p : ∀ j < k, General.Good s j := fun j hj => prev j (by omega)
    exact (ctx hv h hor b p (ih h p)).next

theorem val (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, General.Good s j) {ω ν : HB d J} (hn : Fine s.g ν.1)
    (i : (s.S d J hor k).1.ι) (a : agB ((s.S d J hor k).1.sup i) ω ν)
    (G : Finset (MkB d J)) (y : Fld) :
    (s.S d J hor k).1.val i ω G y = (s.S d J hor k).1.val i ν G y :=
  (all hv hp hor false prev).1 i _ _ hn a _ _

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.val
#print axioms FH.RiskH.NP.Inset.all

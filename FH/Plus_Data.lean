/-
The period-uniform induction for C13. At level k only earlier LCrS statements
are used to estimate the two potentials, including the ordinary increments.
-/
import FH.Plus_Step
import FH.Plus_Residual
import FH.Plus_Bounds
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.R6.CN
open FH.C FH.HI FH.PA FH.PB Classical
open FHG (Fix3 Par)
open FH.RiskH.Bridge (C13At c13_of_costs)
open FH.CN (C12At spn_lokS)


structure Data where
  D : Local
  b : SBas D
  cst : CstF
  F : Fix3
  q : Par
  μ : ℝ
  m : ℝ
  g : ℝ
  A : ℝ
  rk : FHG.RankRule

namespace Data
variable (s : Data)
abbrev c := cq s.cst s.F s.q
abbrev R (k : ℕ) := s.c.Rj s.q.R₀ k
abbrev P := Pm' s.D s.F s.q s.μ s.m
abbrev M (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) := pmC d J s.P hor
abbrev initial (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) : Fam (s.M d J hor) s.g :=
  famC (F0B s.b s.q.ε s.P hor d J s.c.κ s.g)
abbrev S (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ) :=
  FH.R6.stB s.D s.b s.cst s.F s.q s.μ s.m d J hor s.g k
abbrev Φ (k : ℕ) :=
  FH.R6.prefB s.D s.b s.cst s.F s.q s.μ s.m k FHG.Fld.zero s.g
abbrev ΦT (d J : ℕ) [NeZero d] [NeZero J] (k : ℕ) :=
  FH.R6.prefTB s.D s.b s.cst s.F s.q s.μ s.m d J k FHG.Fld.zero s.g

structure Period (k d J : ℕ) : Prop where
  ed : Even d
  eJ : Even J
  hd : 200 * s.R k ≤ d
  hJ : 200 * s.R k ≤ J

def Base (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) : Prop :=
  Mod6 (s.M d J hor) (mGB d J) KiB (Spn (s.initial d J hor)) s.g agB s.c c5 s.q.R₀ ∧
    In5 (M:=s.M d J hor) (mGB d J) agB s.c (s.c.lam s.q.R₀ 0) 14 (s.initial d J hor)

def Good (k : ℕ) : Prop :=
  ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
    LCrS (s.M d J hor) (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl (s.A + 1)

def C12 (k : ℕ) : Prop :=
  ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), s.Period k d J →
    C12At (s.M d J hor) (Spn (s.initial d J hor)) s.g (s.R k)
      (s.S d J hor k).1 s.c.r₀ s.c.K s.c.Ccl s.c.ccl

def Prior (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ) : Prop :=
  Pre5 (mGB d J) (Spn (s.initial d J hor)) agB (thin s.c (s.A + 1)) s.q.R₀ k
    (s.S d J hor k).1 (s.S d J hor k).2

def LC (k : ℕ) : Prop :=
  FHGR.U.LC2 s.rk (FH.P.modelP s.D (FH.R6.prefB s.D s.b s.cst))
    s.F s.q s.μ s.m k s.g (s.q.Λ + 1) 1 s.A

structure Valid : Prop where
  hc : s.c.Ok
  h1 : 1 ≤ s.q.R₀
  hs : 128 ≤ s.q.R₀
  ht : 4 * s.c.C4 * s.c.Cv ≤ s.q.R₀
  ho : 80 * charge s.c * s.c.C4 ≤ s.q.R₀
  hA : 0 ≤ s.A + 1
  hg : 0 ≤ s.g
  he : ∀ i, s.R i = FHG.Rj s.F s.q i
  hsub : FHG.Sub (FH.P.modelP0 s.D) s.q.ε s.μ s.m
  ready : Ready s.c c5 14 s.q.R₀
  base : ∀ k d J [NeZero d] [NeZero J] (hor : Bool), s.Period k d J → s.Base d J hor
  rep : ∀ k d J [NeZero d] [NeZero J], s.Period k d J → s.ΦT d J k = s.Φ k

variable {s : Data} {d J : ℕ} [NeZero d] [NeZero J] {hor : Bool} {k : ℕ}

theorem Period.lower {j : ℕ} (hv : s.Valid) (hp : s.Period k d J) (hj : j ≤ k) :
    s.Period j d J := by
  have he := mul_le_mul_of_nonneg_left (Rj_mon hv.hc hv.h1 hj) (show (0:ℝ) ≤ 200 by norm_num)
  exact ⟨hp.ed,hp.eJ,he.trans hp.hd,he.trans hp.hJ⟩

theorem Valid.prior (hv : s.Valid) (hp : s.Period k d J) (hor : Bool)
    (prev : ∀ j < k, s.Good j) : s.Prior d J hor k := by
  obtain ⟨md,hI⟩ := hv.base k d J hor hp
  exact hv.ready _ hv.hA _ _ _ _ _ _ _ md (spn_ok _ fun a => (hI.ok a).conn.1) hI
    (spn_lokS _ hI.flag) k
    (fun j hj => le_min (hp.lower hv hj.le).hd (hp.lower hv hj.le).hJ)
    (fun j hj => prev j hj d J hor (hp.lower hv hj.le))

theorem Valid.inc (hv : s.Valid) (prev : ∀ j < k, s.Good j) :
    Steps s.c s.q.R₀ s.Φ k := by
  intro i hi ω z T ht
  let n := sid (s.R (i + 1))
  obtain ⟨hn,he⟩ := sid_ge (s.R (i+1))
  have hp : s.Period (i+1) n n := ⟨he,he,hn,hn⟩
  have hp' := hp.lower hv (Nat.le_succ i)
  have p₀ := hv.prior hp' FHG.Fld.zero.hor (fun j hj => prev j (by omega))
  have p₁ := hv.prior hp FHG.Fld.zero.hor (fun j hj => prev j (by omega))
  rw [← hv.rep _ _ _ hp, ← hv.rep _ _ _ hp']
  have h := inc_torus (cst:=narrow s.cst (s.A + 1))
    (thin_ok hv.hc hv.hA) hv.h1 (pre_narrow p₀) (pre_narrow p₁)
    (sid_bound hv.hc hv.h1 i) ω z T ht
  rw [prefTB_narrow,prefTB_narrow] at h
  exact h

end Data
end FH.R6.CN
#print axioms FH.R6.CN.Data.Valid.inc


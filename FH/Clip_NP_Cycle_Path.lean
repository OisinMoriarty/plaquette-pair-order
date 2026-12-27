/-
Both side estimates and the unrestricted support reading follow from
the same restricted lower bounds through the current stage.
-/
import FH.Clip_Two_Read
import FH.Clip_NP_Inset_C13
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Cycle
open FH.C Classical FH.CY FH.RiskH.NP.Part

open FH.PB FH.R6
open FH.R6.CN (thin LCrS)
variable {M : PM} {g R₀ B C₅ A H : ℝ} {j n : ℕ} {y : Fld}
  {U : Pot M} {F : Fam M g} {L : Label M g} {D : Domain M} {c : Cst}
  {Q : M.Cb} {a : M.Pt} {ω : M.Hist} {G : ML M}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
  {T : Set M.Hist} {E : M.Ext → Prop}

structure Input (D : Domain M) (T : Set M.Hist) (E : M.Ext → Prop)
    (mG : MeasurableSpace (ML M)) (Ki : M.Cb → M.Hist → ℕ)
    (agree : Finset M.Cell → M.Hist → M.Hist → Prop)
    (A : ℝ) (c : Cst) (R₀ : ℝ) (F : Fam M g) (j : ℕ) : Prop where
  base : Prepared A c R₀
  cov : Cover M g T E
  kl : LocalK M g T agree
  trim : Inset.Localizer M g T agree
  md : Mod6 M mG Ki (Spn (M:=M) F) g agree c R6.c5 R₀
  fi : R6.In5 mG agree c (c.lam R₀ 0) 14 F
  bal : ∀ X G, Spn (M:=M) F X G → D.balanced G
  per : 200 * c.Rj R₀ j ≤ M.per
  lk : ∀ l ≤ j, LCrS (keep M T) (Spn (M:=M) F) g (c.Rj R₀ l) (pot T (stage c R₀ F l).1)
      c.r₀ c.K c.Ccl c.ccl A

variable (v : Input D T E mG Ki agree A c R₀ F j)
include v

theorem Input.per' {k : ℕ} (h : k ≤ j) : 200 * c.Rj R₀ k ≤ M.per :=
  le_trans (mul_le_mul_of_nonneg_left
    (Rj_mon v.base.hc v.base.th.h1 h) (by norm_num)) v.per

theorem Input.pre {k : ℕ} (h : k ≤ j) :
    CN.Pre5 (M:=keep M T) mG (Spn (M:=M) F) (agrees M T agree) (thin c A) R₀ k
      (pot T (stage c R₀ F k).1) (fam T (stage c R₀ F k).2) :=
  v.cov.prior v.base.hA v.base.pre v.md v.kl (spn_ok F (fun i => (v.fi.ok i).conn.1))
    v.fi (FH.CN.spn_lokS _ v.fi.flag) k
    (fun _ hl => v.per' (hl.le.trans h)) (fun l hl => v.lk l (hl.le.trans h))

theorem Input.md' : Mod6 M mG Ki (Spn (M:=M) F) g agree (thin c A) R6.c5 R₀ :=
  ⟨v.md.rate,v.md.crude,v.md.geo,v.md.bgeo,v.md.balg,v.md.bconn,v.md.den,
    v.md.ms,v.md.loc,v.md.gx,v.md.lx,v.md.mx⟩

theorem Input.reads {k : ℕ} (h : k ≤ j + 1) :
    Inset.Reads T agree (stage c R₀ F k).1 (stage c R₀ F k).2 := by
  induction k with
  | zero => exact ⟨fun a => a.elim,fun i => Inset.from_ok _ (v.fi.ok i)⟩
  | succ k ih =>
    have s : k ≤ j := by omega
    have p : Inset.Context (M:=M) mG Ki (Spn (M:=M) F) agree (thin c A) R6.c5 R₀ T k
        (stage c R₀ F k).1 (stage c R₀ F k).2 :=
      ⟨v.md',v.cov.mod v.md' v.kl,v.trim,v.pre s,v.base.ctl.hc,v.base.th.h1,
        v.per' s,ih (by omega)⟩
    exact p.next

theorem Input.single (hy : ‖y‖ ≤ (thin c A).del R₀ (j+1))
    (s : c.Rj R₀ j ≤ H) (cells : (Fintype.card M.Cell:ℝ) ≤ 4*H^3) :
    Single (dom T D) (envelope H) mG (moves M T Ki) (Spn (M:=M) F) (agrees M T agree)
      (thin c A) R6.c5 R₀ j y (stage c R₀ (fam T F) j).1 (stage c R₀ (fam T F) j).2 := by
  rw [v.cov.stage]
  have p := v.pre le_rfl
  exact ⟨v.cov.mod v.md' v.kl,v.base.ctl.hc,v.base.th,
    okc T (spn_ok F (fun i => (v.fi.ok i).conn.1)),v.bal,
    ⟨v.per,v.lk j le_rfl,p.lab,p.okm,p.pot,p.c17,p.B⟩,
    v.base.h4,hy,v.base.ctl.fuel s cells⟩

end FH.RiskH.NP.Cycle
#print axioms FH.RiskH.NP.Cycle.Input.reads
#print axioms FH.RiskH.NP.Cycle.Input.single

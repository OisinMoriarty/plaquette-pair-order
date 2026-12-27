/-
Prepare the threshold once, before parameters, for both one-rate C.10 sequences.
-/
import FH.CY_Fuel
import FH.Plus_Change
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical

open FH.CN FH.PB FH.BR FH.R6
open FH.R5 (Ok5 TC TCl)
open FH.R6.CN (ThU StartS)
variable {M : PM} {g R₀ B C₅ : ℝ} {j n : ℕ} {y : Fld}
  {U : Pot M} {F : Fam M g} {L : Label M g} {D : Domain M} {c : Cst}
  {Q : M.Cb} {a : M.Pt} {ω : M.Hist} {G : ML M}
  {mG : MeasurableSpace (ML M)} {Ki : M.Cb → M.Hist → ℕ}
  {ok : Finset M.Cell → ML M → Prop} {agree : Finset M.Cell → M.Hist → M.Hist → Prop}
local notation "RR" => c.Rj R₀ j

open FH.R6.CN (thin thin_ok thin_thr uniform_pre LCrS)
variable {A H : ℝ}

structure Prepared (A : ℝ) (c : Cst) (R₀ : ℝ) : Prop where
  hc : c.Ok
  hA : 0 ≤ A
  ctl : Control (thin c A) R₀
  th : ThU (thin c A) R6.c5 R₀
  h4 : 69984 * c.Cv ^ 2 ≤ c.C4
  disc : 2 / (thin c A).cs ≤ R₀
  pre : R6.CN.Ready c R6.c5 14 R₀

def minimum (A : ℝ) (c : Cst) : ℝ :=
  if h : c.Ok ∧ 69984 * c.Cv ^ 2 ≤ c.C4 then
    max (uniform_pre R6.c5 14 h.1 h.2).choose
      (max (R6.CN.thr c R6.c5 h.1).choose (max (floorC (thin c A)) (2 / (thin c A).cs)))
  else 0

theorem prepare (a : 0 ≤ A) (h : c.Ok) (k : 69984 * c.Cv ^ 2 ≤ c.C4)
    (r : minimum A c ≤ R₀) : Prepared A c R₀ := by
  rw [minimum,dif_pos ⟨h,k⟩] at r
  simp only [max_le_iff] at r
  exact ⟨h,a,⟨thin_ok h a,r.2.2.1⟩,
    thin_thr h a ((R6.CN.thr c R6.c5 h).choose_spec.2 R₀ r.2.1).1,k,r.2.2.2,
    (uniform_pre R6.c5 14 h k).choose_spec.2 _ r.1⟩

theorem Prepared.single (r : Prepared A c R₀)
    (md : Mod6 M mG Ki (Spn F) g agree c R6.c5 R₀)
    (p : In5 mG agree c (c.lam R₀ 0) 14 F)
    (bal : ∀ X G, Spn F X G → D.balanced G)
    (per : 200 * RR ≤ M.per)
    (lk : ∀ l ≤ j, LCrS M (Spn F) g (c.Rj R₀ l) (stage c R₀ F l).1
      c.r₀ c.K c.Ccl c.ccl A)
    (hy : ‖y‖ ≤ (thin c A).del R₀ (j+1))
    (s : RR ≤ H) (cells : (Fintype.card M.Cell:ℝ) ≤ 4*H^3) :
    Single D (envelope H) mG Ki (Spn F) agree (thin c A) R6.c5 R₀ j y
      (stage c R₀ F j).1 (stage c R₀ F j).2 := by
  have o := spn_ok F (fun i => (p.ok i).conn.1)
  have q := r.pre A r.hA M mG Ki g agree F (Spn F) md o p
    (fun i => FH.CN.spn_lokS _ (fun a => p.flag a) i) j
    (fun l h => le_trans (mul_le_mul_of_nonneg_left
      (Rj_mon r.hc r.th.h1 h.le) (by norm_num)) per)
    (fun l h => lk l h.le)
  exact ⟨⟨md.rate,md.crude,md.geo,md.bgeo,md.balg,md.bconn,md.den,md.ms,md.loc,
    md.gx,md.lx,md.mx⟩,r.ctl.hc,r.th,o,bal,⟨per,lk j le_rfl,q.lab,q.okm,q.pot,q.c17,q.B⟩,
    r.h4,hy,r.ctl.fuel s cells⟩

#print axioms Prepared.single
end FH.CY

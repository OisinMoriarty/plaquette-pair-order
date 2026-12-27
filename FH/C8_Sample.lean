/-
Lateral and temporal rim estimates both follow from the same rectangle discrepancy bound. Keep the nominal area when subtracting the target.
-/
import FH.C8_Copy
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.C8
open FH FH.QG FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.Fin
local notation "er" => ENNReal.ofReal
open FH.KG FH.QF FH.X
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1150000
open Finset
variable {P : Params} {c : DConst} {Q V : Box} {u : N3} {k n i : ℕ}
open Classical
variable {f : Face} {w r : Record} {W : Box} {a ω : ℝ} {v : V3_D} {T : Tile} {j : ℕ} {hk : 5 ≤ k}
open FH.QG.SH.B (axis pos a1 a2 embed emb_mem_at root root_mem raw raw_tile)
variable {y : N3}
variable {d : CoreDatum} {ts : Fin d.n → ℝ} {lam : Record} {Qc : Box} {b : Action}
  {L L' : List Action} {t : ℝ}
open FH.QG.SH.B (old layer)
variable {x : Site} {E : List Ev} {W₀ : ℝ → Word}
open FH.QG.SH.B (Good amount mem_layer mem_old)
variable {Pal : Palette} {l : Face → ℝ}
variable {J : ℕ} {κ R A U : ℝ}


structure Sample (Q : Box) (P : Params) (T : Tile) (l : Face → ℝ) (J : ℕ) (R : ℝ) where
  ι : Type
  s : Finset ι
  p : ι → ℝ
  q : ι → ℝ
  weight : ι → ℝ
  K : ℝ
  reg : RI s p q weight (pl1 Q T.f J) (pl2 Q T.f J) J (R-257) K (l T.f) R
  cap : K ≤ 13 * R^2 + 6

def Sample.val (m : Sample Q P T l J R) (W : Box) :=
  ∑ i ∈ cut m.s m.p m.q W T, m.weight i

theorem CopyR.sample (h : CopyR Q lam W w T.f) (ht : T ∈ tilesAt T.j)
    (nq : NQ Q κ J R) (hj : J = lastLevel P.B Q.s)
    (hr : Regular Pal P Q lam l) (hn : |P.ν - 1| ≤ 1/400) (hl : |l T.f| ≤ 1) :
    ∃ m : Sample Q P T l J R, flux P W w T = m.val W := by
  by_cases hf : T.f.temporal = true
  · refine ⟨⟨Site,Q.sites,fun x => x.1,fun x => x.2,wS P T.f (QF.wf T.f lam),_,
      ri_tem nq hj hr hn hf,by nlinarith⟩,h.temporal ht hf P⟩
  · have he : T.f.temporal = false := Bool.eq_false_iff.mpr hf
    refine ⟨⟨_,itA lam.acts T.f,p1 lam.acts,p2 lam.acts,wA lam.acts,_,
      (ri_lat nq hj hr he).1,?_⟩,h.lateral ht he P⟩
    nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg R)]

def fuzz (J : ℕ) (κ : ℝ) := 128 * (J:ℝ) + κ

def rimErr (J : ℕ) (κ B r : ℝ) :=
  (2 * fuzz J κ + 4 * B + 2 * (13 * (2*B)^2 + 6) + 20) *
    (2 * (r+(256+κ)) + 2 * fuzz J κ + 4 * B + 2) +
    (256+κ) * (2*r+(256+κ))

theorem area_err {x y r c : ℝ} (h : |x-r| ≤ c) (h' : |y-r| ≤ c) (hx : 0 ≤ x) (hr : 0 ≤ r) :
    |x*y-r^2| ≤ c*(2*r+c) := by
  have hc := (abs_nonneg _).trans h
  rw [show x*y-r^2 = x*(y-r)+(x-r)*r by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hx,abs_of_nonneg hr]
  calc
    _ ≤ (r+c)*c+c*r := by gcongr; linarith [(abs_le.mp h).2]
    _ = _ := by ring

theorem Sample.err (m : Sample Q P T l J R) (nq : NQ Q κ J R)
    (hR : R ≤ 2 * P.B) (hl : |l T.f| ≤ 1) (hc : Clip Q W T J)
    (hs : Shape W κ T) (hp : 0 ≤ T.width W) :
    |m.val W - l T.f * T.width W ^ 2| ≤ rimErr J κ P.B (T.width W) := by
  have e := dir nq T.f
  have hr := nq.r8
  have h := m.reg.tot (by linarith) hl e.2.2.1 e.2.2.2 hc.w hc.x hc.e hc.s hc.y hc.n
  have c0 := nq.k0
  have k := m.reg.K0
  have hx := hs.x
  have hy := hs.y
  have x : 0 ≤ dx W T := sub_nonneg.mpr hc.x
  have y : 0 ≤ dy W T := sub_nonneg.mpr hc.y
  refine (abs_sub_le _ (l T.f * (dx W T * dy W T)) _).trans (add_le_add ?_ ?_)
  · change |m.val W - _| ≤ _
    refine h.trans ?_
    have hf : 0 ≤ fuzz J κ := by unfold fuzz; positivity
    have kr : m.K ≤ 13 * (2*(P.B:ℝ))^2+6 := m.cap.trans (by gcongr)
    change (2 * fuzz J κ + 2 * R + 2 * m.K + 20) *
      (dx W T + dy W T + 2 * fuzz J κ + 2 * R + 2) ≤ _
    apply mul_le_mul _ _ (by positivity) (by positivity)
    · linarith
    · linarith [(abs_le.mp hx).2,(abs_le.mp hy).2]
  · rw [← mul_sub,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hl).trans (area_err hx hy x hp)

end FH.C8
#print axioms FH.C8.Sample.err

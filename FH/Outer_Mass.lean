/-
A unit contribution, even if the bare exterior has completely
inconsistent actions. The zero-prefix kernel equality needs no law
of the exterior.
-/
import FH.Outer_Show
import FH.Proof_Mass
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Outer
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {x : Pl d} {Q : Box}

open FH.R6.CN
variable {V : CbB d J}

theorem one : 1 ≤ Zcirc P g 0 0 Q blank := by
  unfold Zcirc kernel
  refine le_trans ?_ (ENNReal.le_tsum 0)
  refine le_trans ?_ (ENNReal.le_tsum (fun i => i.elim0))
  have hs : simplex Q 0 = Set.univ := by ext ts; simp [simplex,StrictMono]
  have hw : ∀ ts : Fin 0 → ℝ,
      weight P g 0 0 Q blank.wlo blank.whi blank.timed ts (fun i => i.elim0) = 1 := by
    intro ts
    simp [blank,Record.timed,weight,allActs,chron,run,occupation,count,wordAt,Letter.n]
  simp [hs,hw,volume_pi]

theorem positive (hx : ¬ inS V.1 x) (ha : adC P g V.1 (bare J x)) :
    1 ≤ kerC P g V.1 ∅ (bare J x) Set.univ := by
  rw [← Bridge.unmarked_mass ha (realized true hx),wall]
  exact one

theorem conflict (V : CbB d J) (hor : Bool) {z : Site} (hx : ¬ inS V.1 (tp d z))
    (h : Screened P (FHG.Hof g) V.1.s)
    (ht : ∀ j : ℤ, η < |V.1.t0 - j| ∧ η < |V.1.t1 - j|) :
    ∃ e : ExB d J, Realized (pmC d J P hor) V e ∧ adC P g V.1 e ∧
      rcB V.1 e = blank ∧ 1 ≤ kerC P g V.1 ∅ e Set.univ ∧
      (∀ (G : Finset (MkB d J)), (∀ v ∈ G, 0 < dep V.1 v.cell) →
        ∀ᵐ ω : HB d J ∂kerC P g V.1 G e,
          ∀ X : Finset Cell, (z,0) ∈ X → ∀ w, ¬ Shw X w ω) := by
  have hs : 0 ≤ V.1.s := le_trans zero_le_one V.2.2.1
  have ha := admitted (J:=J) hx h ht hs
  refine ⟨bare J (tp d z),realized hor hx,ha,wall,positive hx ha,?_⟩
  intro G hi
  filter_upwards [almost (P:=P) (g:=g) hx hi] with ω hω
  exact fun _ hz w => hω hz rfl w
end FH.RiskH.Outer
#print axioms FH.RiskH.Outer.conflict

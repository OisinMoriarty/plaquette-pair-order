/-
Exact zero-rate displacement formula. The common multiplier depends only on the trial and the exterior.
-/
import FH.CY_TActions
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

def impulse (Q : Box) (J : ℕ) (v : Fin 3 → ℝ) (ω : Hs d) :=
  ∑ i, if inA Q J (ω.2 i,ω.1.2.2 i) then stride v (ω.1.2.2 i) else 0

theorem InTrial.split (r : InTrial V.1 e G ω) (v : Fin 3 → ℝ) :
    impulse V.1 J v ω + (∑ z ∈ G, gain V.1 v z) =
      ∑ i, if inA V.1 J (ω.2 i,ω.1.2.2 i) then cost V.1 J v (ω.2 i,ω.1.2.2 i) else 0 := by
  rw [impulse,←r.sum_marks v,←Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases m : inA V.1 J (ω.2 i,ω.1.2.2 i)
  · by_cases a : isMk (ω.1.2.2 i) = true
    · have e : stride v (ω.1.2.2 i) = 0 := by
        cases t : ω.1.2.2 i with
        | inl => rw [t] at a; contradiction
        | inr => rfl
      simp [m,a,e]
    have k := free_of_in r.free (mem_acs'.mpr ⟨i,rfl⟩) m
    simp [m,a,move_step v m (r.can.gd i) k a]
  simp [m]

omit [NeZero d] in
theorem step_exp (hor : Bool) (v : Fin 3 → ℝ) (a : Ac d) :
    ta hor (tilt v) a = Complex.exp (stride v a : ℂ) := by
  have v0 : tilt v 0 = v 0 := rfl
  have v1 : tilt v 1 = v 1 := rfl
  have v3 : tilt v 3 = 0 := Complex.ofReal_zero
  cases a <;> simp [ta,stride,v0,v1,v3]

theorem wi_exp (Q : Box) (J : ℕ) (P : Params) (hor : Bool) (v : Fin 3 → ℝ) (ω : Hs d) :
    wiT Q P hor J (tilt v) ω = Complex.exp
      ((impulse Q J v ω + v 2 * (ocR J ω (fun x t => inS Q x ∧ inT Q J t) - P.ν * Q.vol):ℝ):ℂ) := by
  have v2 : tilt v 2 = v 2 := rfl
  unfold wiT impulse
  rw [v2,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,Complex.exp_add,Complex.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs
  · exact step_exp _ _ _
  simp

def phase (P : Params) (Q : Box) (v : Fin 3 → ℝ) (e : ExB d J) :=
  Complex.exp ((fence Q v e - v 2 * (P.ν * Q.vol) : ℝ):ℂ)

theorem InTrial.power (r : InTrial V.1 e G ω) (P : Params) (hor : Bool) (v : Fin 3 → ℝ) :
    wiT V.1 P hor J (tilt v) ω * credit V.1 v G = phase P V.1 v e := by
  rw [wi_exp,credit,phase,←Complex.exp_add,←Complex.ofReal_add]
  have k := r.fence (cb_len V) v
  rw [←r.split v] at k
  exact congrArg (fun t : ℝ => Complex.exp (t:ℂ)) (by linarith)

theorem displacement (P : Params) (hor : Bool) (V : CbB d J) (h : HB d J)
    (A : Finset (MkB d J)) (v : Fin 3 → ℝ) (k : ∀ z ∈ G, 0 < dep V.1 z.cell) :
    let M := pmC d J P hor
    let e := extC V.1 h.1 A
    ∀ᵐ ω : HB d J ∂kerC P 0 V.1 G e,
      NoSrc G ∧ M.wi V (tilt v) ω * credit V.1 v G = phase P V.1 v e * M.wi V 0 ω := by
  intro M e
  filter_upwards [trial_ae P V h A k] with ω r
  have w : M.wi V 0 ω = 1 := by
    show wiT V.1 P hor J 0 ω.1 = 1
    unfold wiT
    simp [ta_zero]
  rw [w,mul_one]
  exact ⟨r.plain,r.power P hor v⟩

#print axioms displacement
end FH.CY

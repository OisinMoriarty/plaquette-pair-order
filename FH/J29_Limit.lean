/- At fixed outer index j and sampling cutoff L all geometric and
   scalar requirements hold throughout a tail of n. -/
import FH.J29_Cap
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J29
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J26
variable {ε δ : ℝ} {q : J23.Slot}

open FH.J23 (Frame pin line slots radius cell tile width)
open FH.J21 (levels)

open FH.J27
variable {β ρ μ : ℝ} {L : ℕ}

open FH.J28
variable {g : ℕ → V3_D → ℝ} {Y : V3_D}


lemma many (R : Run A P₀ c) (j k L : ℕ) :
    ∀ᶠ n in atTop, L ≤ levels (R.S n).P (dj (R.D n) j) k := by
  have hB : 0 < P₀.B := by
    obtain ⟨i,a⟩ := (R.ok 0).d1.Bdy
    rw [← (R.ok 0).same.B,a]
    unfold b₀
    positivity
  obtain ⟨x,hx⟩ := FH.lastLevel_tendsto hB L
  filter_upwards [(J16.side_growth R j).eventually_ge_atTop (x*2^k)] with n h
  unfold levels
  rw [(R.ok n).same.B]
  have m := hx (subBox (Qj (R.D n) j) k 0 0 0)
    (show x ≤ dj (R.D n) j / 2^k from (le_div_iff₀ (by positivity)).mpr h)
  exact m.trans (Nat.le_succ _)

lemma tail (R : Run A P₀ c) (j k L l : ℕ) (v : V3_D)
    (hp : 0 < ρ) (hu : 0 < U) :
    ∀ᶠ n in atTop,
      let S := R.S n; let d := dj (R.D n) j; let a := aR S.P (R.D n)
      L ≤ levels S.P d k ∧ 16 < floorSize d k/4 ∧ 1 ≤ floorSize d l ∧
      2000*n3 v ≤ ρ/4*floorSize d l ∧
      16*(1+U)*d^(2+S.P.σ) ≤ ρ/4*(a^2*d^3) := by
  have t (i : ℕ) : Tendsto (fun n => floorSize (dj (R.D n) j) i) atTop atTop := by
    simp_rw [scale_mul]
    exact (J16.side_growth R j).const_mul_atTop (scale_pos _)
  have e := J8.exps R
  have v₁ := e.2.2.1
  have g := J23.dom R j (x:=2+P₀.σ) (by positivity)
    (by linarith [e.2.2.2]) (show 0 ≤ 16*(1+U) by positivity)
    (show 0 < ρ/4 by positivity)
  filter_upwards [many R j k L, (t k).eventually (eventually_gt_atTop (64:ℝ)),
    (t l).eventually_ge_atTop 1, ((t l).const_mul_atTop (show 0 < ρ/4 by positivity)).eventually_ge_atTop
      (2000*n3 v), g] with n a b c d f
  refine ⟨a,by linarith,c,d,?_⟩
  dsimp only
  rw [(R.ok n).same.σ]
  exact f

end FH.J29
#print axioms FH.J29.tail

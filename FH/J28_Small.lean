/- Small discrepancies on every slot force the entire finite part of
   the bill below its allowance. -/
import FH.J28_Basic
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J28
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


variable {u : Draw Q.s k cp}

lemma one (hp : 0 < Q.s) (pa : 0 < a) (bp : 0 < β)
    (l : j < L) (h : q ∈ slots k j)
    (z : gapLine P Q k hk cp lam o a v j q u t ℓ ≤ er (β*a*Q.s^2)) :
    J23.value P a v Q k hk cp lam o q u t ℓ ≤ er (β^2/least k L * (a^2 * Q.s^3)) := by
  unfold gapLine at z
  have w := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ β*a*Q.s^2)).mp z
  unfold J23.value J23.item
  simp only [J23.addr,width h]
  exact ENNReal.ofReal_le_ofReal (price hp (least_pos k L) (radius_ge hp.le k l.le) w)

def total (P : Params) (Q : Box) (k : ℕ) (hk : 5 ≤ k) (cp : ℕ) (lam : Record)
    (o : Site) (a : ℝ) (v : V3_D) (L : ℕ)
    (u : Draw Q.s k cp) (t : ℝ) (ℓ : List Ev) :=
  ∑ q ∈ allSlots k L, gapLine P Q k hk cp lam o a v q.1 q.2 u t ℓ

lemma small (hp : 0 < Q.s) (pa : 0 < a) (bp : 0 < β)
    (bound : ((allSlots k L).card:ℝ)*(β^2/least k L) ≤ ω/2)
    (h : total P Q k hk cp lam o a v L u t ℓ ≤ er (β*a*Q.s^2)) :
    J23.bill P a v Q k hk cp lam o (Finset.range L) u t ℓ ≤ er (J23.allowance ω a Q.s) := by
  let x := β^2/least k L * (a^2*Q.s^3)
  have b (q : Idx) (hq : q ∈ allSlots k L) :
      J23.value P a v Q k hk cp lam o q.2 u t ℓ ≤ er x := by
    have w := Finset.mem_sigma.mp hq
    apply one hp pa bp (Finset.mem_range.mp w.1) w.2
    exact le_trans (Finset.single_le_sum (f:=fun q : Idx => gapLine P Q k hk cp lam o a v q.1 q.2 u t ℓ) (fun _ _ => zero_le _) hq) h
  have y := Finset.sum_le_sum b
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)] at y
  have t₁ := mul_le_mul_of_nonneg_right bound (by positivity : 0 ≤ a^2*Q.s^3)
  rw [mul_assoc] at t₁
  have b₁ := y.trans (ENNReal.ofReal_le_ofReal t₁)
  rw [allSlots,Finset.sum_sigma] at b₁
  exact b₁

end FH.J28
#print axioms FH.J28.small

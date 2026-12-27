/- Charge the exact dyadic cut by the sum of the seam areas, not by the volume of the altered cells. -/
import FH.V22_Cell
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}

structure Division (Q : Box) (d : ℝ) (n : ℕ) where
  S : Set ℝ
  Cs : Finset Site
  dv : Dv (cells n) (cell Q d n) Q S
  crosses : ∀ t ev, Q.t0 < t → t < Q.t1 → t ∉ S → ev.ok Q.sites →
    Cr (cells n) (cell Q d n) t ev → ev ∈ evs Cs
  fee : ∀ c : Case, c.P.ε₀ ≤ 1 →
    cutFee c (cells n) (cell Q d n) Q Cs (4 * packC c.P * (Q.vol/(3*d/4))) ≤
      toll c.P * (Q.vol/(3*d/4))

set_option maxHeartbeats 1200000 in
theorem Fits.division (h : Fits Q d n) : Nonempty (Division Q d n) := by
  let I := Finset.range (n+1)
  let x := zleft Q.x1 (Lof d)
  let y := zleft Q.x2 (Lof d)
  let a := zwidth Q.L1 (Lof d) n
  let b := zwidth Q.L2 (Lof d) n
  have e := h.near
  have e' := e
  rw [h.cube.2.1] at e'
  have l := h.exactSide.trans h.cube.2.2.2.symm
  have h1 := zaxis Q.x1 (residual_le h.size e) h.size.z
  have h2 := zaxis Q.x2 (residual_le h.size e') h.size.z
  obtain ⟨S,h3⟩ := taxis Q.t0 l h.size.one
  have hV : IsP (cell Q d n) I I I x a y b (left Q.t0 d) (fun _ => d) :=
    fun i _ => ⟨rfl,rfl,rfl,rfl,rfl,if_pos h.size.pos⟩
  refine ⟨⟨S,Csite I I x a y b Q,prod_dv h1 h2 h3 hV,Csite_ok h1 h2 h3 hV,?_⟩⟩
  intro C hs
  have hτ := C.P.hτ
  have p := h.size.pos
  have v : 3*d/4 ≤ d := by linarith
  have i1 : (I.card:ℝ)*(3*d/4) ≤ Q.L1 := by
    simp only [I,Finset.card_range,Nat.cast_add,Nat.cast_one]
    have s := h.size
    unfold room at s
    linarith [(abs_le.mp e).1,show 0 ≤ (n:ℝ)*d by positivity,
      Nat.cast_nonneg (α:=ℝ) n]
  have i2 := i1
  rw [h.cube.2.1] at i2
  have i3 : (I.card:ℝ)*(3*d/4) ≤ Q.len := by
    simp only [I,Finset.card_range,Nat.cast_add,Nat.cast_one]
    exact (mul_le_mul_of_nonneg_left v (by positivity)).trans_eq l
  have n1 := bd_sum8 h1 h2 h3 hV
  have n2 := ev_sum8 (Q:=Q) (J1:=I) (J2:=I) (J3:=I) (lo1:=x) (l1:=a) (lo2:=y) (l2:=b)
  have n3 := wd_sum8 h1 h2 h3 hV
  have m1 := (mul_le_of_le_one_right (Nat.cast_nonneg _) hs).trans n1
  rw [show Q.t1-Q.t0 = Q.len from by unfold Box.t1;ring] at n2
  have m2 := mul_le_mul_of_nonneg_left n2 (show 0 ≤ 8 * C.P.τ by positivity)
  have m3 := FH.F8.cost_le Q (by positivity) i1 i2 i3
  have m4 := mul_le_mul_of_nonneg_left m3 (show 0 ≤ 16 + 4224*C.P.τ by positivity)
  unfold cutFee margin toll cells
  linarith only [m1,m2,m4,n3]

#print axioms Fits.division
end FH.V22

/-
A deterministic inequality for the incoming test, with per-move cost on cut moves, now implies the measurable split criterion.
-/
import FH.DT_FromTorus
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

def Priced (P : Params) (m : ℕ) (S : Set ℝ) (I : Finset ι) (B : ι → Box)
    (bs : ι → Fin 3 → ℝ) (β : ℝ) (X : THist → ℝ≥0∞) : Prop :=
  ∀ (w : Word) (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
  ts ∈ Sx 0 m n → (∀ i, ts i ∉ S) → (∀ i, Mv m (ev i)) →
  run (bT m ts ev) w = some w →
  X (tH w ts ev) ≤ er (Real.exp (β * ((lst ts ev).filter fun y => Cr I B y.1 y.2).length +
    ∑ i ∈ I, test P m (tH w ts ev) (bs i) (B i)))

def incoming (P : Params) (Ψ : ℕ → History → ℝ) (m : ℕ) (X : THist → ℝ≥0∞) (w : Word) : Raw :=
  fun _ ts ev => FH.KQ.wT P Ψ m 0 w ev ts * X (tH w ts ev)

theorem carry {a b c d e f g h x y r J : ℝ≥0∞} (ha : a ≤ b*c*d) (hd : d*x ≤ e*f*g)
    (hh : h ≤ y*x) (hJ : c*f*y = J) (hr : b*e = r) :
    a*h ≤ r*J*g := by
  rw [← hJ,← hr]
  calc
    _ ≤ b*c*d*(y*x) := mul_le_mul' ha hh
    _ = b*c*y*(d*x) := by ac_rfl
    _ ≤ b*c*y*(e*f*g) := mul_le_mul' le_rfl hd
    _ = _ := by ac_rfl

theorem priced_le (p : Priced P m S I B bs β X) (ht : ts ∈ Sx 0 m n)
    (htS : ∀ i, ts i ∉ S) (mv : ∀ i, Mv m (ev i)) (cl : run (bT m ts ev) w = some w)
    (hp : L.Perm ((lst ts ev).filter fun y => Cr I B y.1 y.2)) :
    X (tH w ts ev) ≤ er (Real.exp (β * L.length)) *
      er (Real.exp (∑ i ∈ I, test P m (tH w ts ev) (bs i) (B i))) := by
  rw [hp.length_eq, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  exact p w n ts ev ht htS mv cl

theorem incoming_ok (hd : b₀ ∣ m) (hm : 2 ≤ m)
    (h : ts ∈ Sx 0 m n) {Ψ : ℕ → History → ℝ}
    (u : FH.KQ.wT P Ψ m 0 w ev ts ≠ 0) :
    (∀ i, Mv m (ev i)) ∧ run (bT m ts ev) w = some w ∧ Dt m m (wp m w) ts ev := by
  unfold FH.KQ.wT at u
  rw [cube_sites hd (by omega)] at u
  have c : (∀ i, Mv m (ev i)) ∧ run ((tH w ts ev).timed m) w = some w := by
    by_contra t
    exact u (if_neg t)
  obtain ⟨mv,r⟩ := c
  rw [timed_bT h.1 mv] at r
  exact ⟨mv,r,dt_of (by omega) h.1 h.2 mv r⟩

set_option maxHeartbeats 500000 in
theorem field_split (hd : b₀ ∣ m) (hm : 2 ≤ m) (w : Word)
    (D : Dv I B (FHG.tbox m m) S) (a : Covered m S I B A)
    (hΦ : FHGR.U.PotOkM ε₀ (Φp z m)) (p : Priced P m S I B bs β X) :
    Split (FHG.tbox m m) S I B (incoming P (tor Φp z) m X w)
      (er (Real.exp (seamCost m ε₀ + pieceCost I B ε₀))) (toll P β A)
      (locals P (Φp z m) m (wp m w) B bs) := by
  intro n ts ev ht htS L hp
  unfold incoming
  rw [tlen hm] at ht
  by_cases h0 : FH.KQ.wT P (tor Φp z) m 0 w ev ts = 0
  · rw [h0,zero_mul]; exact zero_le _
  obtain ⟨mv,cl,d⟩ := incoming_ok hd hm ht h0
  rw [R8.tor_wT _ _ _ _ hd hm _ ht.1]
  refine carry (tor_raw P D hm hΦ d hp) (open_cut P D hm hΦ d mv cl htS hp bs)
    (priced_le p ht htS mv cl hp) (toll_split P β (cross_data a mv ht.2 htS hp)) ?_
  rw [Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]

end Partition
end FH.DT
#print axioms FH.DT.Partition.field_split


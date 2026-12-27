/- A move contributes only once for a fixed subcube at each level. -/
import FH.J21_Cool
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J21
open FH FH.DR FH.HX.Cu FH.DT.Charge Classical
local notation "er" => ENNReal.ofReal
variable {Q V B : Box} {S : State} {Φ : MPot} {P : Params} {P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}

open FH.HX.Sh (ind_t ind_f ind_meas)

variable {m : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {U : ℝ}

open FH.HX.Sh (J MM Sx ms Sx_meas up_eq up_meas ms_list ind_t ind_f)
open FH.J10 FH.J9 FH.J17 FH.DT FH.J20
variable {f : List Ev → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

open FH.J18 (Scope scale coef)
variable {H : ℝ}

variable {I : Finset CellT} {M : Multiset Ev}

open FH.J12 (Draw Room)
open FH.J15 (near)

variable {T : Tile} {e : Ev}

open FH.J14 (Sample)


def levels (P : Params) (d : ℝ) (k : ℕ) :=
  lastLevel P.B (d/2^k) + 1

def number (P : Params) (d : ℝ) (k : ℕ) :=
  J15.mult k * levels P d k

lemma action_unique {x y : Action} (a : x ∈ hv1 Q e) (b : y ∈ hv1 Q e) : x = y := by
  have h := J15.hv_size Q e
  cases p : hv1 Q e with
  | nil => simp [p] at a
  | cons u L =>
    rw [p,List.length_cons] at h
    have z : L = [] := List.length_eq_zero_iff.mp (by omega)
    simp [p,z] at a b
    exact a.trans b.symm

lemma mult (g : Grid P V k) (Q : Box) (e : Ev) :
    ((coreTiles P V k).filter fun p => hit Q p e).card ≤ number P V.s k := by
  have m : (J15.cubes V k).card ≤ J15.mult k :=
    Finset.card_image_le.trans (by simp [J15.mult])
  let L := J15.cubes V k ×ˢ Finset.range (levels P V.s k)
  have h : L.card ≤ number P V.s k := by
    rw [Finset.card_product, Finset.card_range]
    exact Nat.mul_le_mul_right _ m
  refine le_trans (Finset.card_le_card_of_injOn (fun p => (p.1,p.2.j)) ?_ ?_) h
  · intro p hp
    obtain ⟨i,s,t,_⟩ := member g (Finset.mem_filter.mp hp).1
    have a := (mem_allTiles t).1
    rw [s] at a
    exact Finset.mem_product.mpr ⟨i,Finset.mem_range.mpr (Nat.lt_succ_of_le a)⟩
  · rintro ⟨B,T⟩ ht ⟨D,U⟩ hu e
    obtain ⟨h1,h2⟩ := Prod.mk.inj e
    change B = D at h1
    subst D
    obtain ⟨ht,y,hy,t,y'⟩ := Finset.mem_filter.mp ht
    obtain ⟨_,u,hu,r,u'⟩ := Finset.mem_filter.mp hu
    obtain rfl := action_unique hy hu
    obtain ⟨_,_,a,p⟩ := member g ht
    have z : T = U := J15.uniq p.lat a (t.symm.trans r) h2 y' u'
    rw [z]

def extra (P : Params) (m : ℕ) (Q : Box) (ℓ : List Ev) (p : Box × Tile) :=
  wsum ℓ fun e => tick (hit Q p e ∧ J20.hot P m ℓ e)

lemma extra_nn (P : Params) (m : ℕ) (Q : Box) (ℓ : List Ev) (p : Box × Tile) :
    0 ≤ extra P m Q ℓ p := by
  rw [← wsum_zero ℓ]
  exact wsum_mono fun _ _ => tick_nn _

lemma all_hits (g : Grid P V k) (Q : Box) (e : Ev) :
    (∑ p ∈ coreTiles P V k, tick (hit Q p e)) ≤ number P V.s k := by
  have h : ((((coreTiles P V k).filter fun p => hit Q p e).card:ℕ):ℝ) ≤ number P V.s k :=
    by exact_mod_cast mult g Q e
  simpa [tick,Finset.sum_filter] using h

end FH.J21
#print axioms FH.J21.mult

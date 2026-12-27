/- At most two r² source cells can contribute to a tile. -/
import FH.J21_Hit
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


def bin (T : Tile) (e : Ev) := (along T.f (src e),⌊e.1⌋)

lemma hit_bin (h : hit Q (B,T) e) : bin T e ∈ bins B T := by
  obtain ⟨_,u,v⟩ := hit_cell h
  exact Finset.mem_product.mpr ⟨u,Finset.mem_Icc.mpr ⟨Int.floor_mono v.1,Int.floor_mono v.2.le⟩⟩

lemma same_site {f : Face} {u v : Site} (x : normal f u = normal f v)
    (y : along f u = along f v) : u = v := by
  unfold normal at x;unfold along at y
  cases h : firstAxis f <;> simp [h] at x y
  · exact Prod.ext y x
  · exact Prod.ext x y

lemma same_key {u : Ev} (h : hit Q (B,T) e) (g : hit Q (B,T) u)
    (eq : bin T e = bin T u) : key u = key e := by
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  refine Prod.ext (same_site ((hit_cell g).1.trans (hit_cell h).1.symm) a.symm) ?_
  change ⌊u.1⌋₊ = ⌊e.1⌋₊
  rw [← Int.floor_toNat,← Int.floor_toNat,b]

lemma cool_bound (reg : Valid m ℓ) (hr : Panel B T) (thr : 0 ≤ threshold P m) :
    wsum ℓ (fun e => tick (hit Q (B,T) e ∧ ¬ J20.hot P m ℓ e)) ≤
      P.C₀*(m:ℝ)^(2*P.σ)*T.width B^2 := by
  have u := J20.cool reg thr (hit Q (B,T)) (bin T) (bins B T) (fun _ _ => hit_bin)
    (fun _ _ h _ _ g => same_key h g)
  refine u.trans ((mul_le_mul_of_nonneg_right hr.bins thr).trans ?_)
  unfold threshold
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

lemma hits (Q : Box) (p : Box × Tile) (e : Ev) :
    (((hv1 Q e).filter fun b => b.f = p.2.f ∧ b.foot ∈ p.2.region p.1).length:ℝ) ≤
      tick (hit Q p e) := by
  unfold tick
  split
  · exact_mod_cast (List.length_filter_le _ (hv1 Q e)).trans (J15.hv_size Q e)
  next h =>
    rw [List.filter_eq_nil_iff.mpr]
    · simp
    · intro b hb c;simp only [decide_eq_true_eq] at c; exact h ⟨b,hb,c⟩

lemma kp_bound (Q : Box) (p : Box × Tile) (lam : Record) (ℓ : List Ev) :
    (KP p.1 (J10.read Q lam ℓ) p.2:ℝ) ≤ wsum ℓ (fun e => tick (hit Q p e)) := by
  unfold KP onTile J10.read hv
  dsimp only
  induction ℓ with
  | nil => simp [wsum]
  | cons e L ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,Nat.cast_add]
    exact add_le_add (hits Q p e) ih

end FH.J21
#print axioms FH.J21.cool_bound
#print axioms FH.J21.kp_bound

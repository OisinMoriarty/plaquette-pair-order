/-
Even translation of the open kernel at arbitrary pin rate. This is KQ_Shift with the rate retained and the prescribed list exposed.
-/
import FH.RS16_Fibre
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.KQ FH.HX.Sh
def moveWord (a : Site) (w : Word) : Word := fun x => w ((R3.eAdd a).symm x)
variable {a : Site} {j : ℤ} {Q' : Box}
theorem moving_weight {P : Params} {Φ : Potential} (z₀ : ℝ) (b : Fin 3 → ℝ) (hP : PotOk P Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (w v : Word) (π : List Timed) {n : ℕ} (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    weight P z₀ b (PhiOn Φ Q' .open_) Q' (moveWord a w) (moveWord a v) (π.map (R3.tmap (R3.eAdd a) j)) (fun i => ts i + j) (fun i => shE a (ev i)) =
      weight P z₀ b (PhiOn Φ Q .open_) Q w v π ts ev := by
  have el : allActs (π.map (R3.tmap (R3.eAdd a) j)) (fun i => ts i + j) (fun i => shE a (ev i)) = (allActs π ts ev).map (R3.tmap (R3.eAdd a) j) := by
    unfold allActs
    rw [← chron_sh, List.map_append, List.map_ofFn]
    congr 3; funext i; simp only [Function.comp, R3.tmap, units_sh, pin_sh]
  unfold weight; dsimp only
  rw [el]
  have er1 : run ((allActs π ts ev).map (R3.tmap (R3.eAdd a) j)) (moveWord a w) = (run (allActs π ts ev) w).map fun v x => v ((R3.eAdd a).symm x) := R3.run_map _ _ _ _
  have eo : occupation Q' (moveWord a w) ((allActs π ts ev).map (R3.tmap (R3.eAdd a) j)) = occupation Q w (allActs π ts ev) := occ_sh h _ _
  have ep : PhiOn Φ Q' .open_ ⟨(moveWord a w), (allActs π ts ev).map (R3.tmap (R3.eAdd a) j)⟩ = PhiOn Φ Q .open_ ⟨w, allActs π ts ev⟩ := phi_sh hP e1 e2 h ⟨_, _⟩
  have c : ((∀ i, (shE a (ev i)).ok Q'.sites) ∧ ∃ v₁, run ((allActs π ts ev).map (R3.tmap (R3.eAdd a) j)) (moveWord a w) = some v₁ ∧ ∀ x ∈ Q'.sites, v₁ x = (moveWord a v) x) ↔
      ((∀ i, (ev i).ok Q.sites) ∧ ∃ v₁, run (allActs π ts ev) w = some v₁ ∧ ∀ x ∈ Q.sites, v₁ x = v x) := by
    refine and_congr (forall_congr' fun i => ok_sh h _) ?_
    rw [er1]
    constructor
    · rintro ⟨v₁, h1, h2⟩
      obtain ⟨v', h3, rfl⟩ := Option.map_eq_some_iff.1 h1
      exact ⟨v', h3, fun x hx => by have := h2 _ ((h.mem x).2 hx); simpa [moveWord] using this⟩
    · rintro ⟨v₁, h1, h2⟩
      exact ⟨_, by rw [h1]; rfl, fun x hx => h2 _ ((h.mem _).1 (by rwa [Equiv.apply_symm_apply]))⟩
  have ec : ∀ o, current P Q' (fun i => shE a (ev i)) o = current P Q ev o := fun o => by
    have hv : Q'.vol = Q.vol := by unfold Box.vol; rw [h.L1, h.L2, h.len]
    unfold current; dsimp only; rw [hv]
    have h1 : ∀ hor : Bool, ∀ i, (match shE a (ev i) with | .move _ k p _ p' _ => if k = hor then ((p.n - p'.n : ℤ) : ℝ) else 0 | .pin .. => 0) =
        match ev i with | .move _ k p _ p' _ => if k = hor then ((p.n - p'.n : ℤ) : ℝ) else 0 | .pin .. => 0 := fun hor i => by cases ev i <;> rfl
    exact congrArg₂ (fun x y : ℝ => ![x, y, o - P.ν * Q.vol]) (Finset.sum_congr rfl fun i _ => h1 true i) (Finset.sum_congr rfl fun i _ => h1 false i)
  rw [eo, ep]
  simp only [amp_sh, ec]
  by_cases d : (∀ i, (ev i).ok Q.sites) ∧ ∃ v₁, run (allActs π ts ev) w = some v₁ ∧ ∀ x ∈ Q.sites, v₁ x = v x
  · rw [if_pos d, if_pos (c.2 d)]
  · rw [if_neg d, if_neg fun h' => d (c.1 h')]

theorem moving_kernel {P : Params} {Φ : Potential} (z₀ : ℝ) (b : Fin 3 → ℝ) (hP : PotOk P Φ) (e1 : Even a.1) (e2 : Even a.2) (h : Tr a j Q Q') (w v : Word) (π : List Timed) : kernel P z₀ b (PhiOpen Φ Q') Q' (moveWord a w) (moveWord a v) (π.map (R3.tmap (R3.eAdd a) j)) = kernel P z₀ b (PhiOpen Φ Q) Q w v π := by
  unfold kernel
  refine tsum_congr fun n => ?_
  rw [← (Equiv.arrowCongr (Equiv.refl (Fin n)) (shEq a)).tsum_eq]
  refine tsum_congr fun ev => ?_
  have m1 : ∀ Q : Box, MeasurableSet (simplex Q n) := fun Q => Sx_meas Q.t0 Q.t1 n
  rw [← lintegral_indicator (m1 _), ← lintegral_indicator (m1 _), ← lintegral_add_right_eq_self _ (fun _ : Fin n => (j : ℝ))]
  refine lintegral_congr fun ts => ?_
  have hs : (ts + fun _ => (j : ℝ)) ∈ simplex Q' n ↔ ts ∈ simplex Q n := by
    unfold simplex; simp only [Set.mem_setOf_eq, Pi.add_apply, h.t0, h.t1, add_lt_add_iff_right]
    refine and_congr ⟨fun H i k hik => by have := H hik; simpa using this, fun H i k hik => by have := H hik; simpa using this⟩ Iff.rfl
  by_cases c : ts ∈ simplex Q n
  · rw [Set.indicator_of_mem c, Set.indicator_of_mem (hs.2 c)]; exact moving_weight z₀ b hP e1 e2 h w v π ts ev
  · rw [Set.indicator_of_notMem c, Set.indicator_of_notMem fun h' => c (hs.1 h')]


#print axioms moving_kernel
end FH.RS16

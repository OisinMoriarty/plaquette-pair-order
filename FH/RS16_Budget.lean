/-
Extract the two needed crossing estimates from EvE. The bounds are stable under all time translations.
-/
import FH.RS16_Request
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

theorem gsum_add (f : ℝ → ℝ) (t : ℝ) (l : List ℝ) (a : ℝ) :
    gsum f (a+t) (l.map (· + t)) = gsum f a l := by
  induction l generalizing a with
  | nil => rfl
  | cons x l ih => rw [List.map_cons,gsum,gsum,ih,add_sub_add_right_eq_sub]

theorem Budget.add {l : List ℝ} (m : Budget D Cq Ce l) (t : ℝ) :
    Budget D Cq Ce (l.map (· + t)) := by
  obtain ⟨ord,size,sum⟩ := m
  refine ⟨List.pairwise_map.mpr (ord.imp (fun h => add_lt_add_right h _)),by simpa using size,?_⟩
  cases l with
  | nil => exact sum
  | cons x l => rw [List.map_cons,gsm,gsum_add];exact sum

theorem Cross.budget (m : Cross Q ts ev) (e : FHGR.EvE Q D Cq Ce ⟨n,ts,ev⟩) :
    Budget D Cq Ce (List.ofFn ts) := by
  have ord : (List.ofFn ts).Pairwise (· < ·) :=
    List.pairwise_ofFn.mpr (fun _ _ h => m.clock.1 h)
  have ss : (List.ofFn ts).mergeSort (fun x y => decide (x≤y)) = List.ofFn ts :=
    List.mergeSort_of_sorted (ord.imp fun h => by simpa using h.le)
  unfold FHGR.EvE at e
  dsimp only at e
  rw [m.wall_clock] at e
  refine ⟨ord,e.1,?_⟩
  rw [← ss,← gsm_gaps]
  exact le_trans (le_add_of_nonneg_right (List.sum_nonneg (fun z hz => by
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hz
    exact le_max_left _ _))) e.2

theorem demand_time (Q : Box) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    (demands Q false ts ev).map Prod.fst = List.ofFn ts := by
  simp [demands,Function.comp_def]
theorem demand_size (Q : Box) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) :
    (demands Q false ts ev).length = n := by simp [demands]
theorem Cross.times (m : Cross Q ts ev) (f : Frame Q d) :
    ∀ q ∈ demands Q false ts ev, 1/2 < q.1 ∧ q.1 < Q.t1 := by
  intro q h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  simpa only [f.t] using m.clock.2 i

theorem insert_ext (P : Params) (ha : 0 ≤ h) (f : Frame Q d)
    (hD : 0 < D) (hq : 0 < Cq) (m : Cross Q ts ev) (e : Budget D Cq Ce (List.ofFn ts))
    (hB : B.Countable) (pay : ∀ v, Pays P (Real.exp (-h)) 0 Q.t1 (outside Q d) w v
      ((demands Q false ts ev).map tm) (5*n) B K G) :
    K * er (Real.exp (-((5*n:ℕ)*h + sideCharge P D Cq Ce))) ≤ J 0 Q.t1 G := by
  have b : Budget D Cq Ce ((demands Q false ts ev).map Prod.fst) := by rw [demand_time];exact e
  have t := m.times f
  have hc := side_bound P hD hq b (fun q h => (t _ h).1)
  have q₀ : 0 < Q.t1 := by rw [Box.t1,f.t];linarith [Q.hlen]
  have z := insert_sides (w:=w) P ha q₀ (m.spare f) b.ordered
    (fun q h => ⟨lt_trans (by norm_num) (t _ h).1,(t _ h).2⟩) hB
    (by rw [demand_size];exact pay)
  rw [demand_size] at z
  exact le_trans (mul_le_mul_of_nonneg_left
    (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (neg_le_neg (add_le_add le_rfl hc)))) (zero_le K)) z
#print axioms insert_ext
end FH.RS16

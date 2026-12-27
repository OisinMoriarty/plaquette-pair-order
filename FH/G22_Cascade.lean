import FH.G22_Budget
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

def depthsD (D : ℝ) := Finset.range (⌊D⌋₊+1)

theorem included (h : place D (j+1)) : j ∈ depthsD D := by
  apply Finset.mem_range.mpr
  apply Nat.lt_succ_of_le
  apply Nat.le_floor
  have e : (j:ℝ) ≤ 2^j := by exact_mod_cast (Nat.lt_two_pow_self (n:=j)).le
  have p := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))
  unfold place at h
  rw [pow_succ _ j] at h
  nlinarith

def Cascade (c : Case) (w : Wit) (fl : FreeList) (Z : ℝ) : Prop :=
  ∀ j, place c.D (j+1) → c.a * Real.sqrt (7*2^j) ≤ 1/2 →
    ∀ o, amount (watch c w) o (layer w.Q j) (grains w.Q j) fl ≤
      Z * Real.sqrt (7*2^j) * stock c

theorem Series.cascade (h : Series rk cs ws es n U Z) :
    ∀ᶠ v in (U : Filter Trial), Cascade (cs v.1) (ws v.1) v.2 Z := by
  let G := fun m => depthsD (cs m).D
  have e : ∀ᶠ m in atTop, ((G m).card:ℝ) ≤ Real.exp (1*(cs m).D) := by
    filter_upwards [h.data.top.eventually_ge_atTop 0] with m d
    rw [show G m = Finset.range _ from rfl,Finset.card_range,Nat.cast_add,Nat.cast_one,one_mul]
    exact (add_le_add_right (Nat.floor_le d) _).trans (Real.add_one_le_exp _)
  let I := fun m => layer (ws m).Q
  let f := fun m => grains (ws m).Q
  have p := eventually_all.mpr (fun o => M22.depths h.selected h.data G
    (fun _ j => 7*2^j) I f e o)
  filter_upwards [p] with v g j a b o
  obtain ⟨x,y⟩ := h.cube v.1
  exact g o j (included a) ((at_place x (by rw [y];exact a.mono (Nat.le_succ j))).mesh
    (at_place x (by rw [y];exact a)) y b)

#print axioms Series.cascade
end FH.G22

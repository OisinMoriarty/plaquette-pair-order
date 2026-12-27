/- The two ordinary score components as sums of translated readings. -/
import FH.J24_Vert
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J24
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


lemma bonds (P : Params) (lam : Record) (V B : Box) (n : ℕ)
    (F : ℕ → Patch) (h : ∀ i, (F i).dir ≠ 2) {u : Fin 3}
    (z : unit u 2 = 0)
    (m : ∀ e ∈ ℓ, take B u e = ∑ j ∈ Finset.range n, (F j).move V e) :
    J11.score P B lam (unit u) ℓ = ∑ j ∈ Finset.range n, face P V lam ℓ (F j) := by
  simp only [J11.score,z,zero_mul,add_zero,face,Patch.flux,if_neg (h _),J11.spatial,inside]
  induction ℓ with
  | nil => simp
  | cons e ℓ ih =>
    have a := m e List.mem_cons_self
    rw [List.filter_cons]
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,← a,
      ← ih (fun _ h => m _ (List.mem_cons_of_mem e h))]
    by_cases t : inP B e.1 e.2 <;> simp [take,t]

lemma horizontal (P : Params) (lam : Record) (h : 0 < E.dt) (n : ℕ)
    (nt : ∀ e ∈ ℓ, e.1 ≠ V.t0 + E.t) :
    J11.score P (box (wx E (n+1)) V h) lam (unit 0) ℓ =
      ∑ j ∈ Finset.range n, face P V lam ℓ (sx E j) :=
  bonds _ _ _ _ _ (sx E) (fun _ => by simp [sx,xr]) (by simp [unit])
    (fun e he => spatial_read h V _ (nt e he))

lemma vertical (P : Params) (lam : Record) (h : 0 < E.dt) (n : ℕ)
    (nt : ∀ e ∈ ℓ, e.1 ≠ V.t0 + E.t) :
    J11.score P (box (wy E (n+1)) V h) lam (unit 1) ℓ =
      ∑ j ∈ Finset.range n, face P V lam ℓ (sy E j) :=
  bonds _ _ _ _ _ (sy E) (fun _ => by simp [sy,yr]) (by simp [unit])
    (fun e he => vertical_read h V _ (nt e he))

end FH.J24
#print axioms FH.J24.horizontal
#print axioms FH.J24.vertical

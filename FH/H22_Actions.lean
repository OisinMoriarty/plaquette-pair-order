import FH.H22_Foot
import FH.H22_Cash
import FH.H22_Cap
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

variable {a : Action} {T : Tile} {f : Vec → ℝ}

theorem pulse_sum (φ : Energy) (l : List Action) (L b : ℝ)
    (u : ∀ a ∈ l, |(a.u.dn:ℝ)| ≤ 1)
    (v : ∀ a ∈ l, |φ a.u.x a.t - b| ≤ L) :
    |(l.map (pulse φ)).sum - (sumDn l:ℝ)*b| ≤ l.length * L := by
  induction l with
  | nil => simp [sumDn]
  | cons x l h =>
    have s := u x (by simp)
    have t := v x (by simp)
    have a := h (fun y hy => u y (by simp [hy])) (fun y hy => v y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,sumDn,Int.cast_add,List.length_cons,
      Nat.cast_add,Nat.cast_one] at a ⊢
    rw [add_mul,add_sub_add_comm,add_mul,one_mul,add_comm _ L]
    exact (abs_add_le _ _).trans (add_le_add (by
      rw [pulse,←mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) s).trans t) a)

theorem Genuine.tile_cash (a : Genuine rk c w fl) (u : CapsNear w.Q w.wall)
    (g : Sloped f K) (h : Thick w.Q) (m : T ∈ tilesAt j) :
    |FH.Fin.onSum w.Q w.wall (pulse (wallProbe w.Q f)) T -
      (sumDn (onTile w.Q w.wall T):ℝ)*(w.Q.s*tmean_D f T)| ≤
      KP w.Q w.wall T * (K*gap w.Q.s j) := by
  refine pulse_sum _ _ _ _ (fun y hy => a.delta (List.mem_filter.mp hy).1) ?_
  intro x hx
  obtain ⟨t,y⟩ := List.mem_filter.mp hx
  obtain ⟨e,v⟩ := touched a.wall u t
  simp only [decide_eq_true_eq] at y
  obtain ⟨s,z,r,_⟩ := a.wall.1 _ t
  exact g.probe h s ⟨z.le,r.le⟩ (by rw [←y.1];exact v) (by rw [←y.1,←e];exact y.2) m

#print axioms Genuine.tile_cash
end FH.H22

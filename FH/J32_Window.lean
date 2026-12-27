/- A thin time window intersects at most three times its length in
   integer time cells. Lengths of at least one include both endpoints. -/
import FH.J31_Limit
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J32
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

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)


def inWin (W B : Box) (T : Tile) (t d : ℝ) (e : Ev) :=
  hit W (B,T) e ∧ t ≤ e.1 ∧ e.1 < t+d

def windows (B : Box) (T : Tile) (t d : ℝ) :=
  J21.xy B T ×ˢ Finset.Icc ⌊t⌋ ⌊t+d⌋

lemma time_cells (hd : 1 ≤ d) (t : ℝ) :
    ((Finset.Icc ⌊t⌋ ⌊t+d⌋).card:ℝ) ≤ 3*d := by
  have h : ⌊t⌋ ≤ ⌊t+d⌋ := Int.floor_mono (by linarith)
  rw [Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (t+d),Int.lt_floor_add_one t]

lemma cells (p : Panel B T) (hd : 1 ≤ d) (t : ℝ) :
    ((windows B T t d).card:ℝ) ≤ 6*T.width B*d := by
  have a : ((J21.xy B T).card:ℝ) ≤ 5/4*T.width B := by
    unfold J21.xy; split;exact (p.y_card p.h1).2;exact (p.x_card p.h1).2
  rw [windows,Finset.card_product,Nat.cast_mul]
  refine (mul_le_mul a (time_cells hd t) (by positivity) (by linarith [p.width])).trans ?_
  nlinarith [p.width]

lemma count (reg : J20.Valid m ℓ) (p : Panel B T) (thr : 0 ≤ threshold P m)
    (hd : 1 ≤ d) (t : ℝ) (W : Box) :
    wsum ℓ (fun e => tick (inWin W B T t d e)) ≤
      extra P m W ℓ (B,T) + 6*T.width B*d*(m:ℝ)^(2*P.σ) := by
  have v := J20.cool reg thr (inWin W B T t d) (J21.bin T) (windows B T t d)
    (fun _ _ h => Finset.mem_product.mpr ⟨(J21.hit_cell h.1).2.1,Finset.mem_Icc.mpr
      ⟨Int.floor_mono h.2.1,Int.floor_mono h.2.2.le⟩⟩)
    (fun _ _ h _ _ g => J21.same_key h.1 g.1)
  have a : threshold P (m:ℝ) ≤ (m:ℝ)^(2*P.σ) := by
    unfold threshold
    exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  have u := v.trans (mul_le_mul (cells p hd t) a thr (by
    have := p.width; have : 0 ≤ T.width B := by linarith
    have : 0 ≤ d := by linarith
    positivity))
  refine le_trans ?_ (add_le_add le_rfl u)
  unfold extra
  rw [← wsum_add]
  refine wsum_mono fun e _ => ?_
  by_cases h : J20.hot P m ℓ e
  · simpa [tick,h] using (tick_mono (p:=inWin W B T t d e)
      (q:=hit W (B,T) e) fun x => x.1)
  · simp [tick,h]

end FH.J32
#print axioms FH.J32.count

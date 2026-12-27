/- Unit source cells that can hit each translated tile. -/
import FH.J21_Panel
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


def px (B : Box) (j i : ℕ) := xplane B.ph.o.1 B.ph.up1 B.x1 (B.x1+B.L1) j i
def py (B : Box) (j i : ℕ) := xplane B.ph.o.2 B.ph.up2 B.x2 (B.x2+B.L2) j i

def xy (B : Box) (T : Tile) :=
  if firstAxis T.f then Finset.Ico (py B T.j T.k1) (py B T.j (T.k1+1))
  else Finset.Ico (px B T.j T.k1) (px B T.j (T.k1+1))

def bins (B : Box) (T : Tile) := xy B T ×ˢ spanT B T.j T.k2

lemma card_bound {i j : ℤ} (h : 8192 ≤ d)
    (s : |((j-i:ℤ):ℝ) - d| < 256 + 256 / (2:ℝ)^k) :
    d*7/8 ≤ ((Finset.Ico i j).card:ℝ) ∧ ((Finset.Ico i j).card:ℝ) ≤ 5/4*d := by
  have u : (256:ℝ)/2^k ≤ 256 := div_le_self (by norm_num) (one_le_pow₀ (by norm_num))
  rw [abs_lt] at s
  have n : 0 ≤ j-i := by exact_mod_cast (show (0:ℝ) ≤ ((j-i:ℤ):ℝ) by linarith)
  rw [Int.card_Ico,← Int.cast_natCast,Int.toNat_of_nonneg n]
  constructor <;> linarith

lemma Panel.x_card (h : Panel B T) {i : ℕ} (p : i < 2^T.j) :
    let x := ((Finset.Ico (px B T.j i) (px B T.j (i+1))).card:ℝ)
    T.width B*7/8 ≤ x ∧ x ≤ 5/4*T.width B :=
  card_bound h.width (FH.Fin.tile_width _ _ _ _ h.lat.1 h.lat.2.2.1 B.s 256 h.x _ _ p)

lemma Panel.y_card (h : Panel B T) {i : ℕ} (p : i < 2^T.j) :
    let x := ((Finset.Ico (py B T.j i) (py B T.j (i+1))).card:ℝ)
    T.width B*7/8 ≤ x ∧ x ≤ 5/4*T.width B :=
  card_bound h.width (FH.Fin.tile_width _ _ _ _ h.lat.2.1 h.lat.2.2.2 B.s 256 h.y _ _ p)

lemma Panel.span (h : Panel B T) :
    ((spanT B T.j T.k2).card:ℝ) ≤ 5/4*T.width B := by
  have hr := h.width
  have e : tplane B T.j (T.k2+1) - tplane B T.j T.k2 = T.width B := by
    unfold tplane Tile.width;rw [h.t];push_cast;ring
  have le : ⌊tplane B T.j T.k2⌋ ≤ ⌊tplane B T.j (T.k2+1)⌋ :=
    Int.floor_mono (by linarith)
  rw [spanT,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast
  linarith [Int.floor_le (tplane B T.j (T.k2+1)),Int.lt_floor_add_one (tplane B T.j T.k2)]

lemma Panel.bins (h : Panel B T) : ((J21.bins B T).card:ℝ) ≤ 2*T.width B^2 := by
  have u : ((xy B T).card:ℝ) ≤ 5/4*T.width B := by
    unfold xy; split;exact (h.y_card h.h1).2;exact (h.x_card h.h1).2
  rw [J21.bins,Finset.card_product,Nat.cast_mul]
  refine le_trans (mul_le_mul u h.span (by positivity) (by linarith [h.width])) ?_
  nlinarith [sq_nonneg (T.width B)]

end FH.J21
#print axioms FH.J21.Panel.bins

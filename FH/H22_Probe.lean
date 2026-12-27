import FH.H22_Position
import FH.H22_Sign
import FH.H22_Strict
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

variable {f : Vec → ℝ}

theorem interval (r : σ = 1 ∨ σ = -1) (s : 0 ≤ D)
    (h : -2*L ≤ σ*t ∧ σ*t ≤ 0) : |D*t + (D*L)*σ| ≤ D*L := by
  rcases r with rfl|rfl <;> rw [abs_le] <;>
    constructor <;> linarith [mul_le_mul_of_nonneg_left h.1 s,mul_le_mul_of_nonneg_left h.2 s]

theorem Genuine.probe (h : Genuine rk c w fl) (s : FHE.SgnOk σ w.m)
    (x : ∀ y ∈ zone, -2*L ≤ σ*f y ∧ σ*f y ≤ 0)
    (a : (w.h fl).M = 0 ∨ c.D*L ≤ radius Y c) :
    pins w fl (wallProbe w.Q f) / M22.stock c ≤ debt Y c w fl := by
  have p := w.Q.hlen.trans_eq h.cube.1.2.2.2
  have u := h.obtain_pins s.2 (L:=w.Q.s*L) (φ:=wallProbe w.Q f)
    (fun _ h₀ _ ht => interval s.1 p.le (x _ (position_mem h₀ ht)))
  rw [h.cube.2] at u
  have r : pins w fl (wallProbe w.Q f) ≤ radius Y c * (((w.h fl).M:ℝ)-|(w.m:ℝ)|) := by
    rcases a with e|e
    · have z := h.absM
      rw [e,Nat.cast_zero,abs_nonpos_iff] at z
      simpa only [z,abs_zero,e,Nat.cast_zero,sub_zero,mul_zero] using u
    · exact u.trans (mul_le_mul_of_nonneg_right e (sub_nonneg.mpr h.absM))
  have d := p.trans_eq h.cube.2
  have t : 0 < c.a := amp_pos _ _ d
  refine (div_le_div_of_nonneg_right r (mul_nonneg t.le (pow_pos d _).le)).trans_eq ?_
  rw [debt,M22.time_eq,radius]
  field_simp

#print axioms Genuine.probe
end FH.H22

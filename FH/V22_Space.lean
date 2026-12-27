/- The first cells have the exact rounded length. The final cell absorbs all rounding errors. -/
import FH.V22_Normal
import FH.SH_PInput
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.V22
open FH FH.U
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y : Fixd} {P : Params} {w : Wit} {c : Case}
    {f : Flag} {r : Cnd} {h : MHist} {V Q : Box} {T : Tile} {fl : FreeList}
    {A C D q₀ t u β σ η κ ζ ε kmax cq Cq Df0 CA : ℝ} {n j k : ℕ}
    {q : (Fin 3 → ℝ) → ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
open FH.HX.Cu FH.R4 FH.QG.SH.MF FH.F8 FH.BR
open FH.HX.Sh hiding tmE
variable {x : ℤ} {L p m : ℕ} {d s : ℝ} {G : Graph} {F : Tilt G}
    {Fl : List Flag} {lam : Record} {E : ExtM}

def zleft (x : ℤ) (p i : ℕ) : ℤ := x + ↑i * ↑p
def zwidth (L p n i : ℕ) : ℕ := if i = n then L - n*p else p

theorem zaxis (x : ℤ) (h : n*p ≤ L) (h₀ : 0 < p) :
    AxZ (Finset.range (n+1)) (zleft x p) (zwidth L p n) x L := by
  have E (i : ℕ) : zleft x p i = x + ↑(i * p) := by simp [zleft]
  have end_le {i j : ℕ} (hj : j ∈ Finset.range (n+1)) (ij : i < j) :
      zleft x p i + zwidth L p n i ≤ zleft x p j := by
    have := Finset.mem_range.mp hj
    have h' := Nat.mul_le_mul_right p ij
    rw [Nat.succ_mul] at h'
    rw [E,E,zwidth,if_neg (by omega : i ≠ n)]
    omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [E,zwidth]
    split_ifs with e
    · subst i; omega
    · have := Finset.mem_range.mp hi
      have b := Nat.mul_le_mul_right p (by omega : i+1 ≤ n)
      rw [Nat.succ_mul] at b
      omega
  · intro z hz hz'
    by_cases a : (n*p:ℕ) ≤ (z-x).toNat
    · refine ⟨n,Finset.mem_range.mpr (Nat.lt_succ_self n),?_⟩
      rw [E,zwidth,if_pos rfl];omega
    let i := (z-x).toNat / p
    have m : i < n := (Nat.div_lt_iff_lt_mul h₀).mpr (not_le.mp a)
    have l : i*p ≤ (z-x).toNat := Nat.div_mul_le_self _ _
    have u : (z-x).toNat < (i+1)*p := (Nat.div_lt_iff_lt_mul h₀).mp (Nat.lt_succ_self i)
    rw [Nat.succ_mul] at u
    refine ⟨i,Finset.mem_range.mpr (by omega),?_⟩
    rw [E,zwidth,if_neg m.ne];omega
  · intro i hi j hj z iz zi jz zj
    rcases lt_trichotomy i j with l|e|r
    · exact absurd (zi.trans_le (end_le hj l)) (not_lt.mpr jz)
    · exact e
    · exact absurd (zj.trans_le (end_le hi r)) (not_lt.mpr iz)
  · rw [Finset.sum_range_succ,Finset.sum_congr (s₂:=Finset.range n) rfl
      (show ∀ i ∈ Finset.range n, zwidth L p n i = p from
        fun i hi => if_neg (Finset.mem_range.mp hi).ne)]
    simp only [Finset.sum_const,Finset.card_range,smul_eq_mul,zwidth,ite_true]
    omega

#print axioms zaxis
end FH.V22

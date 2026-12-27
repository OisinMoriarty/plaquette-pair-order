/-
Cyclic scans on half-open integer intervals, and the exact widths of the spatial ranges of rounded tiles.
-/
import FH.DT_CurrentGrid
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

namespace Net
open Classical
open Mesh
variable {m L : ℕ} [NeZero m] [NeZero L] {t u : ℝ} {P : Params} {h : THist} {i k s : ℕ}

variable {j a b : ℕ} {o x : ℤ} {z : Site} {hm : 0 < m} {f : Face}

theorem scan {n : ℕ} (m : ℕ) [NeZero m] {u : ℤ} {X : ZMod m}
    (h : (x:ZMod m) = X) (x₀ : o ≤ x) (x₁ : x < o + m) (u₀ : o ≤ u) (u₁ : u + n ≤ o + m)
    (v : ℝ) :
    (∑ i ∈ Finset.range n, if X = (u:ZMod m) + i then v else 0) =
      if u ≤ x ∧ x < u+n then v else 0 := by
  have t (i : ℕ) (hi : i ∈ Finset.range n) : X = (u:ZMod m)+i ↔ x = u+i := by
    rw [← h,← Int.cast_natCast i,← Int.cast_add,ZMod.intCast_eq_intCast_iff]
    have hi := Finset.mem_range.1 hi
    constructor
    · exact uniqZ (NeZero.pos m) ⟨x₀,x₁⟩ ⟨by omega,by omega⟩
    · exact fun e => by rw [e]
  by_cases p : u ≤ x ∧ x < u+n
  · rw [if_pos p,Finset.sum_eq_single_of_mem (x-u).toNat (Finset.mem_range.2 (by omega))]
    · rw [if_pos ((t _ (Finset.mem_range.2 (by omega))).2 (by omega))]
    · exact fun i hi ne => if_neg fun e => ne (by have := (t i hi).1 e; omega)
  · rw [if_neg p]
    exact Finset.sum_eq_zero fun i hi => if_neg fun e =>
      p (by have := (t i hi).1 e; have := Finset.mem_range.1 hi; omega)

def start (m j k : ℕ) := xp m 0 j k
def width (m j k : ℕ) := (spanX m 0 j k).card

theorem xp_eq (hd : b₀ ∣ m) (o : ℤ) (j k : ℕ) :
    xp m o j k = o + start m j k := by
  obtain ⟨r,rfl⟩ := hd
  have g (a : ℤ) : xp (b₀*r) a j k = a + 256*FH.Fin.gplane false 0 r j k := by
    have h := FH.Fin.xplane_eq a false 0 r j k
    rw [mul_zero,add_zero] at h
    unfold xp
    push_cast
    exact h
  rw [start,g,g,zero_add]

theorem start_end (m j : ℕ) : start m j 0 = 0 ∧ start m j (2^j) = m := by
  induction j with
  | zero => simp [start,xp,xplane]
  | succ j ih =>
    have h (p : ℕ) : start m (j+1) (p*2) = start m j p := by
      simp [start,xp,xplane]
    exact ⟨h 0 |>.trans ih.1,by rw [pow_succ,h,ih.2]⟩

theorem next (hd : b₀ ∣ m) (j k : ℕ) :
    start m j k + width m j k = start m j (k+1) := by
  have z : xp m 0 j k ≤ xp m 0 j (k+1) := xp_mono hd 0 j (Nat.le_succ k)
  rw [width,spanX,Int.card_Ico,Int.toNat_of_nonneg (sub_nonneg.2 z)]
  unfold start
  omega

theorem start_range (hd : b₀ ∣ m) (hk : k < 2^j) :
    0 ≤ start m j k ∧ start m j k + width m j k ≤ m := by
  rw [next hd]
  have a := (start_end m j)
  exact ⟨a.1.symm.le.trans (xp_mono hd 0 j (Nat.zero_le k)),
    (xp_mono hd 0 j hk).trans a.2.le⟩

theorem width_le (hd : b₀ ∣ m) (hr : 1024 ≤ rj m j) (hk : k < 2^j) :
    (width m j k:ℝ) ≤ 2*rj m j :=
  (spanX_le (o:=0) hd hr hk).trans (by linarith)

theorem width_ge (hd : b₀ ∣ m) (hr : 1024 ≤ rj m j) (hk : k < 2^j) :
    rj m j / 2 ≤ (width m j k:ℝ) := by
  have w := FH.Fin.tile_width 0 false 0 m (by simp) hd m 0 (by simp) j k hk
  rw [zero_div,add_zero,abs_lt] at w
  have u : ((start m j (k+1)-start m j k:ℤ):ℝ) - rj m j > -256 := w.1
  rw [← next hd,add_sub_cancel_left] at u
  push_cast at u
  linarith

theorem xmem (hd : b₀ ∣ m) (j k : ℕ) (o x : ℤ) :
    (x:ℝ) ∈ Set.Ico (xp m o j k:ℝ) (xp m o j (k+1)) ↔
    o+start m j k ≤ x ∧ x < o+start m j k+width m j k := by
  rw [Set.mem_Ico,xp_eq hd,xp_eq hd,← next hd,← add_assoc]
  norm_cast

theorem row_sum {A : Type} [AddCommMonoid A] (u : ℤ) (n : ℕ) (F : ℤ → A) :
    ∑ i ∈ Finset.Ico u (u+n), F i = ∑ i ∈ Finset.range n, F (u+i) := by
  symm
  refine Finset.sum_bij (fun i _ => u+i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    simp only [Finset.mem_Ico]
    omega
  · intro i _ j _ e
    dsimp only at e
    omega
  · intro x hx
    rw [Finset.mem_Ico] at hx
    exact ⟨(x-u).toNat,Finset.mem_range.2 (by omega),by dsimp only; omega⟩

end Net
end FH.DT
#print axioms FH.DT.Net.scan
#print axioms FH.DT.Net.width_ge


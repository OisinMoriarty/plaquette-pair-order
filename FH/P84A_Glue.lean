/-
A fixed cut is an exact product of event-list integrals up to the crossing potential at the seam.
-/
import FH.P84A_Compare
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

variable {B : ℝ}

def divided (P : Params) (Φ : MPot) (d : ℕ) (a b c : ℤ) (i k : PA.KT d) : Integrand :=
  fun M => ∑ m, link a b c (sample P Φ d a b i m) (sample P Φ d b c m k) M

theorem divided_mm (hΦ : FHG.PotOkM ε Φ) : MM (divided P Φ d a b c i k) := by
  intro n ev
  refine Finset.measurable_sum _ (fun m _ => ?_)
  exact meas_link (sample_mm hΦ) (sample_mm hΦ) n ev

theorem divided_int (hΦ : FHG.PotOkM ε Φ) (ab : a ≤ b) (bc : b ≤ c) :
    J a c (divided P Φ d a b c i k) =
      ∑ m, windowW P Φ d a b i m * windowW P Φ d b c m k := by
  unfold divided windowW
  rw [FH.DT.Charge.J_sum _ (fun _ => meas_link (sample_mm hΦ) (sample_mm hΦ))]
  exact Finset.sum_congr rfl fun m _ =>
    integrate_link (Int.cast_le.mpr ab) (Int.cast_le.mpr bc) (sample_mm hΦ) (sample_mm hΦ)

theorem divided_list (h : Srt L) (p : ∀ e ∈ L, (a:ℝ) < e.1 ∧ e.1 < c) :
    divided P Φ d a b c i k L = ∑ m, pair P Φ d a b c i m k L := by
  have h1 : Srt (early b L) := List.Pairwise.filter _ h
  have h2 : Srt (late b L) := List.Pairwise.filter _ h
  unfold divided link pair
  exact Finset.sum_congr rfl fun m _ => by
    rw [low_section (fun e he => (p e he).1),high_section (fun e he => (p e he).2),
      sample_list h1,sample_list h2]

theorem fixed_cut {G H : Integrand}
    (s : ℝ) (p : ∀ M : List Ev, Srt M → (∀ e ∈ M, (a:ℝ) < e.1 ∧ e.1 < c) →
      (∀ e ∈ M, e.1 ≠ s) → G M ≤ H M) : J a c G ≤ J a c H := by
  refine J_le (Set.countable_singleton s) (fun n ts ev m g => ?_)
  rw [ms_list]
  refine p _ (srt_ofFn ev m.1) ?_ ?_
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hq
    exact m.2 i
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.1 hq
    exact g i

theorem window_cut (hd : 0 < d) (hΦ : FHGR.U.PotOkM ε Φ) (hB : 9 ≤ B)
    (ab : a < b) (bc : b < c) (P : Params) (i k : PA.KT d) :
    er (Real.exp (-(B*d^2))) * windowW P Φ d a c i k ≤
      ∑ m, windowW P Φ d a b i m * windowW P Φ d b c m k := by
  rw [← divided_int hΦ.toPotOkM ab.le bc.le,windowW,← J_mul (sample_mm hΦ.toPotOkM)]
  refine fixed_cut b fun L h p ht => ?_
  rw [sample_list h,divided_list h p]
  exact density_cut hd hΦ hB h ht ab bc P i k

theorem window_glue (hΦ : FHGR.U.PotOkM ε Φ) (hB : 9 ≤ B)
    (ab : a < b) (bc : b < c) (P : Params) (i k : PA.KT d) :
    er (Real.exp (-(B*d^2))) *
      (∑ m, windowW P Φ d a b i m * windowW P Φ d b c m k) ≤ windowW P Φ d a c i k := by
  rw [← divided_int hΦ.toPotOkM ab.le bc.le,windowW,← J_mul (divided_mm hΦ.toPotOkM)]
  refine fixed_cut b fun L h p ht => ?_
  rw [sample_list h,divided_list h p]
  exact density_glue hΦ hB h ht ab bc P i k

theorem cut (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (hB : 9 ≤ B) (P : Params) (hu : 1 ≤ u) (hv : 1 ≤ v) (i k : PA.KT d) :
    er (Real.exp (-(B*d^2))) * W P Φ d (u+v) i k ≤ O10.through (W P Φ d) u v i k := by
  have m := window_cut (d:=d) (by omega) hΦ hB (a:=0) (b:=u) (c:=(u:ℤ)+v)
    (by omega) (by omega) P i k
  simp only [translate hd hΦ.toPotOkM ch] at m
  unfold O10.through W
  rw [Nat.cast_add]
  exact m

theorem glue (hd : 2 ≤ d) (hΦ : FHGR.U.PotOkM ε Φ) (ch : Chron (fun Y h => Φ Y h []))
    (hB : 9 ≤ B) (P : Params) (hu : 1 ≤ u) (hv : 1 ≤ v) (i k : PA.KT d) :
    er (Real.exp (-(B*d^2))) * O10.through (W P Φ d) u v i k ≤ W P Φ d (u+v) i k := by
  have m := window_glue (d:=d) hΦ hB (a:=0) (b:=u) (c:=(u:ℤ)+v)
    (by omega) (by omega) P i k
  simp only [translate hd hΦ.toPotOkM ch] at m
  unfold O10.through W
  rw [Nat.cast_add]
  exact m

#print axioms divided_int
#print axioms window_cut
#print axioms window_glue
#print axioms cut
#print axioms glue
end FH.P84A

/-
FH.Short17_Area. Every class uses at most 3b² bond origins. The factor b² is offset by a time interval of length 1/b².
-/
import FH.Short17_Class
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Short17
open FH FH.U FH.BP FH.HX.Cu FH.DR
open Classical
local notation "er" => ENNReal.ofReal

open FH.HX.Sh (ms MM Sx ms_list Sx_meas ind_t ind_f)
open FH.J17 (Legal)
variable {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
    {Q : Box} {P : Params} {M : List Ev} {T r : ℝ} {c : Case} {w : Wit}
    {rk : RankRule} {D C γ : ℝ} {L : List ℝ}

open FH.HX.Sh (J MM.indmul J_congr J_classes ms_forall)
open FH.DT.Charge (card_ms card_mm)
variable {I S : Finset Cell} {z z' : Cell} {t : ℝ} {e : FreeEvent}
    {M' : Multiset Ev} {F : Cell → ℕ → ℝ≥0∞}

open FH.QG.SH.MF (anchor)
open FH.Hot8 (prize bill price Fits intensity bill_zero bill_nn)
variable {b : ℕ}
def slab (b : ℕ) (i : ℤ) := Finset.Ico (i*b) ((i+1)*b)
def square (b : ℕ) (x : Site) := (slab b x.1) ×ˢ (slab b x.2)
def origins (b : ℕ) (x : Site) := (square b x).biUnion Hot8.sites

theorem slab_mem (hb : 0 < b) (x : ℤ) : x ∈ slab b (x / b) := by
  have hn : 0 < (b:ℤ) := by exact_mod_cast hb
  exact Finset.mem_Ico.mpr ⟨Int.ediv_mul_le _ hn.ne',Int.lt_ediv_add_one_mul_self _ hn⟩

theorem cls_mem (hb : 0 < b) (h : cls b z t e) : e ∈ BR.evs (origins b z.1) := by
  have m : ∀ y ∈ Hot8.sites (anchor e), y ∈ origins b z.1 := by
    intro y hy
    rw [← h.2]
    exact Finset.mem_biUnion.mpr ⟨anchor e,Finset.mem_product.mpr
      ⟨slab_mem hb _,slab_mem hb _⟩,hy⟩
  obtain ⟨he,_⟩ := h
  cases e with
  | pin => contradiction
  | move x o a j a' j' =>
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,o,a,j,a',j'),Finset.mem_product.mpr
      ⟨m x ?_,Finset.mem_univ _⟩,rfl⟩)
    cases o <;> simp [Hot8.sites,anchor,nbr]

theorem budget (b : ℕ) (x : Site) : (BR.evs (origins b x)).card ≤ 1584 * b^2 := by
  have g (i : ℤ) : (slab b i).card = b := by
    rw [slab,Int.card_Ico,show (i+1)*(b:ℤ)-i*b = (b:ℤ) by ring,Int.toNat_natCast]
  have t (y : Site) : (Hot8.sites y).card ≤ 3 := by
    unfold Hot8.sites
    exact (Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) _)
  have u : (origins b x).card ≤ 3 * b^2 := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun y _ => t y).trans ?_)
    rw [Finset.sum_const,smul_eq_mul,square,Finset.card_product,g,g]
    exact le_of_eq (by ring)
  have := BR.evs_card (origins b x)
  omega
#print axioms cls_mem
#print axioms budget
end FH.Short17

/-
Measurability and one-box pressure comparison for heterogeneous fields. The crossing buffer includes moves wrapped across the torus as well as moves split between boxes.
-/
import FH.DT_PiecePath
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

def wraps (m : ℕ) (L : List Ev) : List Ev :=
  L.filter fun y => Wr m y.2 ∧ FHG.okT m y.2 ∧ 0 < y.1 ∧ y.1 < m

def seam (m : ℕ) (w : Word) (L : List Ev) := recT m w (wraps m L)
def cuts (m : ℕ) (L : List Ev) := L.filter fun y => ¬Wr m y.2

def piece (m : ℕ) (w : Word) (L : List Ev) (Q : Box) :=
  recP Q (seam m w L) (cuts m L)

theorem seam_str (h0 : 0 ≤ str) (hm : 2 ≤ m) (w : Word) (L : List Ev) :
    Unrestricted str (FHG.tbox m m) (seam m w L) := by
  refine recT_str h0 hm w ?_
  intro y hy
  obtain ⟨a,d,c⟩ := of_decide_eq_true (List.mem_filter.1 hy).2
  exact ⟨d,a,c⟩

def locals (P : Params) (Φ : FHG.MPot) (m : ℕ) (w : Word) (B : ι → Box)
    (bs : ι → Fin 3 → ℝ) : Loc ι := fun L i M =>
  ∑' z : Wd (B i).sites,
    FH.HX.Sh.up (Wk P 0 (bs i) (FHG.PhiOnM Φ (B i) .open_ []) (B i)
      z.1.1 z.1.2 (piece m w L (B i) z.1.1 z.1.2).timed) M

def cap (P : Params) (Φ : FHG.MPot) (str : ℝ) (B : ι → Box) (bs : ι → Fin 3 → ℝ) (i : ι) : ℝ≥0∞ :=
  16 ^ (B i).sites.card * SC P 0 (bs i) Φ (B i) (Unrestricted str (B i))

theorem mm_loc (hΦ : FHGR.U.PotOkM ε₀ Φ) (L : List Ev) (i : ι) :
    MM (locals P Φ m w B bs L i) := by
  intro n ev
  unfold locals
  refine Measurable.ennreal_tsum fun z => ?_
  exact up_meas _ (fun n ev => FH.P.weight_meas hΦ.toPotOkM P 0 (bs i) (B i) .open_ _ _ _ ev) n ev

theorem local_cap (D : Dv I B (FHG.tbox m m) S) (hΦ : FHGR.U.PotOkM ε₀ Φ)
    (hm : 2 ≤ m) (h0 : 0 ≤ str) (L : List Ev) (i : ι) (hi : i ∈ I) :
    J (B i).t0 (B i).t1 (locals P Φ m w B bs L i) ≤ cap P Φ str B bs i := by
  have meas : ∀ z : Wd (B i).sites, MM
      (FH.HX.Sh.up (Wk P 0 (bs i) (FHG.PhiOnM Φ (B i) .open_ []) (B i)
        z.1.1 z.1.2 (piece m w L (B i) z.1.1 z.1.2).timed)) :=
    fun z => up_meas _ fun n ev => FH.P.weight_meas hΦ.toPotOkM P 0 (bs i) (B i) .open_ _ _ _ ev
  unfold locals cap
  rw [J_tsum meas]
  refine le_trans (ENNReal.tsum_le_tsum fun z => ?_) (Wd_sum _ _)
  have hz : Unrestricted str (B i) (piece m w L (B i) z.1.1 z.1.2) :=
    recP_str h0 D hi (seam_str h0 hm w L) _ _ _
  refine le_iSup₂_of_le (piece m w L (B i) z.1.1 z.1.2) hz ?_
  exact le_of_eq (Zo_J P 0 (bs i) Φ (B i) _).symm

theorem local_le {i : ι} {u v : Word} (hz : ∀ x, x ∉ (B i).sites → u x = .e ∧ v x = .e)
    (hs : Srt ℓ) :
    wL P 0 (bs i) (FHG.PhiOnM Φ (B i) .open_ []) (B i) u v
      (piece m w L (B i) u v).timed ℓ ≤ locals P Φ m w B bs L i ℓ := by
  rw [← up_wk _ _ _ _ _ _ _ _ hs]
  exact ENNReal.le_tsum (⟨(u,v),hz⟩ : Wd (B i).sites)

end Partition
end FH.DT
#print axioms FH.DT.Partition.mm_loc
#print axioms FH.DT.Partition.local_cap
#print axioms FH.DT.Partition.local_le


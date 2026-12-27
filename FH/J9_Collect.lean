/- D.17' item 3, finite-size tilted cut. The parent event depends on
   actual core end words, with no supremum over those words. -/
import FH.J9_Price
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J9
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.HX.Cu.KQ (recP_str)
variable {r M p E L : ℝ} {f : List Ev → ℝ≥0∞}

def hist (S : State) (b : V3_D) (Q : Box) (lam : Record) (f : List Ev → ℝ≥0∞) : ℝ≥0∞ :=
  FHG.kernelF S.P 0 b (PhiOn S.Φ Q .open_) Q lam.wlo lam.whi lam.timed
    fun fl => f (lst fl.2.1 fl.2.2)

def Meas (f : List Ev → ℝ≥0∞) := ∀ (n : ℕ) (ev : Fin n → FreeEvent),
    Measurable fun ts : Fin n → ℝ => f (lst ts ev)

lemma hist_eq (h : FH.KQ.Sup S Φ) (b : V3_D) (Q : Box) (lam : Record) (f : List Ev → ℝ≥0∞) :
    hist S b Q lam f = FHG.ZoF S.P 0 b Φ .open_ Q lam (fun fl => f (lst fl.2.1 fl.2.2)) := by
  rw [hist,h.1]; rfl

lemma hist_one (S : State) (b : V3_D) (Q : Box) (lam : Record) :
    hist S b Q lam (fun _ => 1) = Zfree S b .open_ Q lam := by
  unfold hist FHG.kernelF Zfree Zcirc kernel
  simp only [mul_one]

theorem collect (h : FH.KQ.Sup S Φ) (hb : FHG.n3 b ≤ 1)
    (q : Quote S b r M p E) (g : Layout Q B r M) (hl : Unrestricted 16 Q lam)
    (fam : Family B F dat G) (cap : ∀ i ∈ F, 4 * ((dat i).n : ℝ) ≤ L)
    (meas : Meas f) (reads : Reads B lam f (pick B lam F dat G)) :
    hist S b Q lam f ≤
      er (Real.exp (p*(Q.vol-B.vol) + 26*E + seam S.P.τ*M^2 + L)) * mass S b B F dat G := by
  obtain ⟨C,D,c,hd,he,hw⟩ := g.partition
  have eq : Bx Q B 1 center = B := if_pos rfl
  have rr : Reads (Bx Q B 1 center) lam f (pick B lam F dat G) := eq.symm ▸ reads
  have hw' : FH.HX.Cu.KQ.InB Q lam :=
    fun a ha => ⟨(hl a ha).1,(hl a ha).2.1,(hl a ha).2.2.1⟩
  have key := FH.HX.Cu.J9.cut_int (P := S.P) D has_center le_rfl zero_le_one hb h.2
      hw' (C := fun i => Unrestricted 16 (Bx Q B 1 i))
      (fun i hi l u v => recP_str (by norm_num) D hi hl l u v)
      (e := .open_) trivial rr meas c
  rw [hist_eq h]
  rw [eq] at key
  refine key.trans ((integral h hb fam cap Q lam _).trans ?_)
  rw [← er_exp]
  rw [show (fun (x y : Index) => Classical.propDecidable (x = y)) =
    (inferInstance : DecidableEq Index) from Subsingleton.elim _ _]
  exact mul_le_mul_right' (mul_le_mul_right' (seam_price h q g hd he hw) _) _

lemma cancel {X Y : ℝ≥0∞} {x y : ℝ} (lo : lower (y + x) X)
    (hi : X ≤ er (Real.exp y) * Y) : lower x Y := by
  rw [FH.KQ.low_iff] at lo ⊢
  have hf := mul_le_mul_left' (lo.trans hi) (er (Real.exp (-y)))
  rw [er_exp, ← mul_assoc, er_exp, neg_add_cancel, Real.exp_zero,
    ENNReal.ofReal_one, one_mul, neg_add_cancel_left] at hf
  exact hf

end FH.J9
#print axioms FH.J9.collect

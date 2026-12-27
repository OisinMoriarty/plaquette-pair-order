/-
The C.17 summability arguments from R6_Pref with the potential exposed
as a parameter. In this branch the suprema run over retained histories.
-/
import FH.Clip_NP_Inset_Induct
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6
open FH.R5 (TC TCl Ok5)
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

open FH.RiskH.NP.Part FH.RiskH.Part Classical
variable {k j : ℕ} {U : Pot M} {F : Fam M g} {L : Label M g}

theorem new_sum {i : ℕ} {V : Pot M} (hgen : ∀ a, V.gen a = i)
    (C17' : FH.C.C17 c R₀ (i + 1) (U.add V)) (z : M.Cell) :
    ∑' a : V.ι, (if z ∈ V.sup a then supN (c.del R₀ (i + 1)) (V.val a) else 0) ≤
      er (xj c R₀ i) := by
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun T => ?_
  have h := C17' i (Nat.lt_succ_self i) z ((T.filter fun a => z ∈ V.sup a).map ⟨Sum.inr, Sum.inr_injective⟩) (by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 ha
    exact ⟨hgen b, (Finset.mem_filter.1 hb).2⟩)
  rw [Finset.sum_map] at h
  rw [← Finset.sum_filter]
  exact h
theorem old_sum (hc : c.Ok) (hR : 1 ≤ R₀) {i : ℕ}
    (hgen : ∀ a, U.gen a < i) (h : FH.C.C17 c R₀ i U) (z : M.Cell) :
    ∑' a : U.ι, (if z ∈ U.sup a then supN (c.del R₀ (i + 1)) (U.val a) else 0) ≠ ⊤ := by
  have le : ∑' a : U.ι, (if z ∈ U.sup a then supN (c.del R₀ (i + 1)) (U.val a) else 0) ≤
      ∑ k ∈ Finset.range i, er (c.C4 * c.Rj R₀ k ^ 9 * Real.exp (-(c.lam R₀ k * 2 ^ k))) := by
    rw [ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun T => ?_
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (s := T.filter fun a => z ∈ U.sup a) (t := Finset.range i) (g := U.gen)
      (fun a _ => Finset.mem_range.2 (hgen a))]
    refine Finset.sum_le_sum fun k hk => le_trans (Finset.sum_le_sum fun a ha => ?_) (h k (Finset.mem_range.1 hk) z ((T.filter fun a => z ∈ U.sup a).filter fun a => U.gen a = k)
      fun a ha => ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩)
    have dk : c.del R₀ (i + 1) ≤ c.del R₀ (k + 1) := by
      have mono : ∀ n, c.del R₀ (k + 1 + n) ≤ c.del R₀ (k + 1) := fun n => by
        induction n with
        | zero => exact le_rfl
        | succ n ih => exact (FH.BR.del_anti hc hR (k + 1 + n)).trans ih
      have := mono (i - k); rwa [show k + 1 + (i - k) = i + 1 by have := Finset.mem_range.1 hk; omega] at this
    exact iSup_mono fun w => iSup_mono fun G => iSup_le fun y => le_iSup_of_le ⟨y.1, y.2.trans dk⟩ le_rfl
  exact ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top) le
theorem pot_add (S : Set M.Hist) (U V : Pot M) :
    pot S (U.add V) = (pot S U).add (pot S V) := by
  unfold pot Pot.add
  congr 1
  funext i
  cases i <;> rfl

end FH.RiskH.NP.Inset
namespace FH.RiskH.NP.Inset
open FH.RiskH.Inset
open FH.R6 FH.R6.CN FH.RiskH.NP.Part FH.RiskH.Part FH.RiskH.NP.General FH.RiskH.General Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {s : Data} {k : ℕ}

variable {hor : Bool}

abbrev V (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ) :=
  Vpot (s.S d J hor k).1 (s.S d J hor k).2 (s.R k) (2 ^ k) k

abbrev disc (s : Data) (k : ℕ) := (thin s.c (s.A+1)).del s.q.R₀ (k+1)

def cost (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ)
    (a : (V s d J hor k).ι) := supN (disc s k) ((pot (chosen s.g d J) (V s d J hor k)).val a)

def budget (s : Data) (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool) (k : ℕ)
    (T : Finset (Pl d × Fin J)) :=
  ∑' a, if hul (d:=d) (J:=J) ((V s d J hor k).sup a) = T then cost s d J hor k a else 0

theorem all_le (p1 : Prior s (k+1) d J hor false) :
    ∑' a, (if ((V s d J hor k).sup a).Nonempty then cost s d J hor k a else 0) ≤
    ((4 * (d * d * J) : ℕ) : ℝ≥0∞) * er (xj s.c s.q.R₀ k) := by
  have h : FH.C.C17 (thin s.c (s.A+1)) s.q.R₀ (k+1)
      (pot (chosen s.g d J) ((s.S d J hor k).1.add (V s d J hor k))) := p1.c17
  rw [pot_add] at h
  refine (all_sum (P:=model s.g d J s.P hor) (fun a => (V s d J hor k).sup a) _).trans
    ((Finset.sum_le_sum fun z _ => new_sum (fun _ => rfl) h z).trans (le_of_eq ?_))
  rw [Finset.sum_const,nsmul_eq_mul]
  congr 2
  show Fintype.card ((Pl d × Fin J) × Option (Fin 3)) = _
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_option]
  ring

theorem finite (p1 : Prior s (k+1) d J hor false) {T : Finset (Pl d × Fin J)}
    (hT : T.Nonempty) : budget s d J hor k T ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
    (le_trans (ENNReal.tsum_le_tsum fun a => ?_) (all_le p1))
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hul_ne (h1 ▸ hT)) h2
  · exact zero_le _
  · exact zero_le _

end FH.RiskH.NP.Inset
#print axioms FH.RiskH.NP.Inset.finite

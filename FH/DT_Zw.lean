/-
The marked graph insertion uses at most 3n full edges and 10n marks. Transfer the graph estimate to the original prefix.
-/
import FH.DT_OpenCost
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

namespace Charge
open Classical
variable {n : ℕ} {Q : Box} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

theorem mt_card (ts : Fin n → ℝ) (ev : Fin n → FreeEvent) (Λ : ℝ) :
    (mt (inserted ts ev Λ).marks).card ≤ n * 10 := by
  unfold mt
  refine (List.toFinset_card_le _).trans ?_
  rw [List.length_map]
  have f {n : ℕ} (α : Type) (g h : Fin n → α) (l : List (Fin n)) :
      (l.flatMap (fun i => [g i,h i])).length = l.length * 2 := by
    induction l with
    | nil => simp
    | cons i l ih => simp [ih,Nat.add_mul]
  unfold Graph.marks
  rw [List.length_append,List.length_map,f,List.length_finRange]
  refine (Nat.add_le_add_right (List.length_filter_le _ _) _).trans ?_
  rw [List.length_finRange]
  change n*2+n*2+(n+(n+n))*2 ≤ n*10
  omega

def chargeSum (Q : Box) (G : Graph) := ∑ e, if Full Q G e then (G.edge e).charge else 0

theorem charge_bound (hΛ : 0 ≤ Λ) :
    chargeSum Q (inserted ts ev Λ) ≤ (3*Λ)*n := by
  unfold chargeSum
  refine (Finset.sum_le_sum (g := fun _ => Λ) fun e _ => ?_).trans ?_
  · rw [price_edge]
    split <;> simp [hΛ]
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change ((n+(n+n) : ℕ):ℝ) * Λ ≤ _
    push_cast
    exact le_of_eq (by ring)

theorem zw_eq (P : Params) (rk : RankRule) (Ψ : MPot) (lam : Record)
    (he : ∀ i, Interior Q (ts i) (ev i)) :
    Zw rk P 0 0 Ψ .open_ Q lam (inserted ts ev Λ) ⊤ [] (fun _ => 1) =
    er (Real.exp (-chargeSum Q (inserted ts ev Λ))) * kernel P 0 0 (PhiOnM Ψ Q .open_ (inserted ts ev Λ).marks)
      Q lam.wlo lam.whi (presG Q lam (inserted ts ev Λ)) := by
  let G := inserted ts ev Λ
  have u : nSrc Q G = 0 := by
    unfold nSrc
    apply Finset.card_eq_zero.2
    exact Finset.filter_eq_empty_iff.2 fun v _ a => a.2 (node_free (ev:=ev) (ts:=ts) v).1
  have v : edgeX Q 1 G (fun _ => 0) = 0 := by simp [edgeX]
  unfold Zw ZG
  rw [u,v]
  simp [kernelF,kernel,chargeSum]

theorem kernel_cmp (P : Params) (p : ℝ) (lam : Record) (pres : List Timed)
    {f g : History → ℝ} {L : ℝ} (h : ∀ x, f x - g x ≤ L) :
    kernel P 0 0 f Q lam.wlo lam.whi pres ≤
    er (Real.exp L) * kernel {P with p := p} 0 0 g Q lam.wlo lam.whi pres := by
  unfold kernel
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => ?_
  rw [← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ev => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ts => ?_
  unfold weight
  dsimp only
  split_ifs
  swap
  · simp
  have a0 : 0 ≤ ∏ i, amplitude P 0 (ev i) := Finset.prod_nonneg fun i _ => by
    have := P.hτ
    cases ev i <;> simp only [amplitude] <;> positivity
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le,mul_left_comm (Real.exp L),← Real.exp_add]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) a0)
  simpa only [sub_le_iff_le_add',add_assoc,add_left_comm,add_comm] using
    (add_le_add (le_refl (P.τ * P.μ * occupation Q lam.wlo (allActs pres ts ev) +
      ∑ i, (0 : Fin 3 → ℝ) i * current P Q ev (occupation Q lam.wlo (allActs pres ts ev)) i))
      (sub_le_iff_le_add.mp (h ⟨lam.wlo,allActs pres ts ev⟩)))

theorem charge_graph (P : Params) (rk : RankRule) (p : ℝ) (lam : Record)
    {m : ℕ} (hm : 0 < m) (hΛ : 0 ≤ Λ) {Φ Ψ : MPot} (pf : FHGR.U.PotOkM P.ε₀ Φ) (pg : FH.U.PotOkM P.ε₀ Ψ)
    {δ : Finset Cell → ℝ} (hd : ∀ X h, |Φ X h [] - Ψ X h []| ≤ δ X)
    {B C : ℝ} (hi : Inc δ B) (hb : (m:ℝ)^3 * B ≤ C)
    (he : ∀ i, Interior (FHG.tbox m m) (ts i) (ev i)) :
    kernel P 0 0 (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) (FHG.tbox m m) lam.wlo lam.whi
      (presG (FHG.tbox m m) lam (inserted ts ev Λ)) ≤
    er (Real.exp (C + (3*Λ+20) * n)) *
      Zw rk {P with p := p} 0 0 Ψ .open_ (FHG.tbox m m) lam (inserted ts ev Λ) ⊤ [] (fun _ => 1) := by
  rw [zw_eq _ _ _ _ he,← mul_assoc,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  refine kernel_cmp P p lam _ (fun h => ?_)
  have t : ((mt (inserted ts ev Λ).marks).card:ℝ) ≤ (n:ℝ) * 10 := by exact_mod_cast mt_card ts ev Λ
  refine (mark_loss hm pf pg hd hi _ h).trans ?_
  have v := charge_bound (ts:=ts) (ev:=ev) (Q:=FHG.tbox m m) hΛ
  linarith [mul_le_of_le_one_right (Nat.cast_nonneg (mt (inserted ts ev Λ).marks).card) pf.small]
end Charge
end FH.DT
#print axioms FH.DT.Charge.charge_graph



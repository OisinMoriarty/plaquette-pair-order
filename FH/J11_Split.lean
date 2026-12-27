/- Charge an additional tilt on any selected piece. Crossing moves
   retain the original amplitude as prescribed by the regional current. -/
import FH.J11_Meas
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J11
open FH FH.HX.Cu FH.HX.Cu.J9 FH.BR FH.QG.SH.MF Classical
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params}
  {lam : Record} {b h : V3_D} {n : ℕ}
  {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}
variable {ι : Type} {I : Finset ι} {Z : ι → Box} {U : Set ℝ} {i₀ : ι} {C : Finset Site}
open FH.HX.Cu.KQ (InB recP_str)


def jump (P : Params) (C : Finset Site) (e : FreeEvent) : ℝ≥0∞ :=
  if e ∈ evs C then er (2*P.τ) else 0

lemma jump_sum (P : Params) (C : Finset Site) :
    ∑' e, jump P C e ≤ er (2*P.τ*(evs C).card) := by
  unfold jump
  rw [tsum_eq_sum (s:=evs C) fun e h => if_neg h,
    Finset.sum_congr rfl fun e h => if_pos h,Finset.sum_const,nsmul_eq_mul,
    ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),mul_comm]

lemma jumps (P : Params) (hb : FHG.n3 b ≤ 1)
    (h : ∀ y ∈ L, y.2.ok Q.sites ∧ y.2 ∈ evs C) :
    er (L.map (ampL P 0 b)).prod ≤ (L.map fun y => jump P C y.2).prod := by
  induction L with
  | nil => simp
  | cons y L ih =>
    obtain ⟨ok,mem⟩ := h y List.mem_cons_self
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      ENNReal.ofReal_mul (ampL_nn le_rfl _),jump,if_pos mem]
    exact mul_le_mul' (ENNReal.ofReal_le_ofReal (ampL_le (y:=y) le_rfl zero_le_one hb ok))
      (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

def field (i₀ : ι) (b h : V3_D) (i : ι) := if i = i₀ then b+h else b

def pieces (Z : ι → Box) (i₀ : ι) (P : Params) (Φ : MPot) (b h : V3_D) (lam : Record) : Pieces ι :=
  fun i L u w => pay P Φ (field i₀ b h i) (Z i) (recP (Z i) lam L u w)

def margin (I : Finset ι) (Z : ι → Box) (ε : ℝ) :=
  er (Real.exp (2 * ((∑ i ∈ I, (bdC (Z i)).card : ℕ) * ε)))

lemma split_law (D : Dv I Z Q U) (hi : i₀ ∈ I) (hs : FH.KQ.Sup S Φ)
    (hb : FHG.n3 b ≤ 1) (h : V3_D) (hl : InB Q lam)
    (hc : ∀ t e, Q.t0 < t → t < Q.t1 → t ∉ U → e.ok Q.sites →
      Cr I Z t e → e ∈ evs C) :
    Split Q I Z U (raised S.P Φ b h Q (Z i₀) lam) (pieces Z i₀ S.P Φ b h lam)
      (margin I Z S.P.ε₀) (jump S.P C) := by
  intro ℓ sorted' times ne L hL
  have h0 : pay S.P Φ b Q lam ℓ ≠ 0 := left_ne_zero_of_mul ne
  have ok : ∀ y ∈ ℓ, y.2.ok Q.sites := by
    by_contra hn; apply h0; unfold pay wL; dsimp only; rw [if_neg (fun he => hn he.1)]
  obtain ⟨u,w,off,_,occ,H⟩ := FH.HX.Cu.J9.cut_pt D le_rfl hs.2 hl (e := .open_) trivial
    sorted' times hL h0
  have hJ : ∀ y ∈ L, y.2.ok Q.sites ∧ y.2 ∈ evs C := by
    intro y hy
    obtain ⟨inl,cr⟩ := List.mem_filter.1 (hL.mem_iff.1 hy)
    obtain ⟨a,b,c⟩ := times y inl
    exact ⟨ok y inl,hc _ _ a b c (ok y inl) (of_decide_eq_true cr)⟩
  refine ⟨u,w,off,?_⟩
  unfold raised
  let W := fun i => pay S.P Φ b (Z i) (recP (Z i) lam L (u i) (w i)) (inside (Z i) ℓ)
  have e : pay S.P Φ b Q lam ℓ ≤ margin I Z S.P.ε₀ * er (L.map (ampL S.P 0 b)).prod *
      ∏ i ∈ I, W i := H
  refine (mul_le_mul_right' (e.trans (mul_le_mul_right'
    (mul_le_mul_left' (jumps S.P hb hJ) _) _)) _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_left' ?_ _
  let Y := fun i => pieces Z i₀ S.P Φ b h lam i L (u i) (w i) (inside (Z i) ℓ)
  change (∏ i ∈ I, W i) * _ ≤ ∏ i ∈ I, Y i
  have f : ∏ i ∈ I.erase i₀, W i = ∏ i ∈ I.erase i₀, Y i := by
    refine Finset.prod_congr rfl fun i hi' => ?_
    unfold Y W pieces field
    rw [if_neg (Finset.ne_of_mem_erase hi')]
  rw [← Finset.mul_prod_erase I W hi,← Finset.mul_prod_erase I Y hi,f,mul_right_comm]
  refine mul_le_mul_right' ?_ _
  unfold Y W pieces field
  have sr : Srt (inside (Z i₀) ℓ) := sorted'.filter _
  rw [if_pos rfl,← pay_tilt _ _ _ _ _ _ sr]
  unfold charge score
  rw [← occ _ hi]; exact le_rfl

end FH.J11
#print axioms FH.J11.split_law

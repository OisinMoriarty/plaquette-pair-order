/-
Two distinct temporal losses. Wrapped terms meet one of two planes. Large-diameter terms cost at most 4 d² by the weighted A1 norm.
-/
import FH.P84A_Seam
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.P84A
open FH FHG FH.HX.Cu FH.HX.Sh FH.DT FH.DT.Mirror FH.DT.Temporal FH.F4 Classical
local notation "er" => ENNReal.ofReal
variable {P : Params} {Φ : MPot} {ε : ℝ} {d u v n : ℕ} {X : Finset Cell}
  {a b c j : ℤ} {L : List Ev} {l l' : List Timed} {w y z : Word} {i k m : PA.KT d}

open FH.R4

def wrapped (Φ : MPot) (d u : ℕ) (h : History) (X : Finset Cell) : ℝ :=
  if contained d 0 u X then 0 else R4.kap d u (tcells d u) X * Φ X h []

def truncated (Φ : MPot) (d u : ℕ) (h : History) (X : Finset Cell) : ℝ :=
  if 4*cdiam X < u then 0 else contribution Φ d 0 u h X

theorem share_ne {p : Cell} (hp : p ∈ X) (h : p.1 ∈ sites d) : share d X ≠ 0 := by
  have e : (X.filter fun z => z.1 ∈ sites d).Nonempty := ⟨p,Finset.mem_filter.2 ⟨hp,h⟩⟩
  have u := Finset.card_pos.mpr e
  have v := Finset.card_pos.mpr (show X.Nonempty from ⟨p,hp⟩)
  unfold share
  positivity

theorem wrapped_hit (hΦ : FHGR.U.PotOkM ε Φ) {h : History}
    (k : wrapped Φ d u h X ≠ 0) :
    ∃ z ∈ plane d 0 ∪ plane d u, z ∈ X := by
  have no : ¬ contained d 0 u X := fun g => k (if_pos g)
  rw [wrapped,if_neg no] at k
  have co : FH.B.Conn X := by
    by_contra r
    exact right_ne_zero_of_mul k (hΦ.conn _ r _ _)
  obtain ⟨hd,p,hp,hx⟩ := kap_mem (left_ne_zero_of_mul k)
  have d1 := hd.trans_le (min_le_left _ _)
  obtain ⟨s,t⟩ := Finset.mem_product.1 hp
  obtain ⟨t0,t1⟩ := Finset.mem_Ico.1 t
  have m := share_ne hx s
  by_cases l : ∃ y ∈ X, y.2 < 0
  · obtain ⟨y,hy,ty⟩ := l
    obtain ⟨z,hz,hX⟩ := meet_plane m d1 co hy hx ty t0
    exact ⟨z,Finset.mem_union_left _ hz,hX⟩
  push_neg at l
  obtain ⟨y,hy,ty⟩ : ∃ y ∈ X, (u:ℤ) ≤ y.2 := by
    by_contra! f
    exact no ⟨⟨p,hx⟩,d1,fun z hz => ⟨l z hz,f z hz⟩⟩
  obtain ⟨z,hz,hX⟩ := meet_plane m d1 co hx hy t1 ty
  exact ⟨z,Finset.mem_union_right _ hz,hX⟩

theorem wrapped_bound (hΦ : FHGR.U.PotOkM ε Φ) (d u : ℕ) (h : History) :
    Summable (wrapped Φ d u h) ∧ |∑' X, wrapped Φ d u h X| ≤ 18*(d:ℝ)^2 := by
  obtain ⟨β,r⟩ := envelope hΦ.toPotOkM
  have m := r.charge (f:=wrapped Φ d u h) (plane d 0 ∪ plane d u) zero_le_one (by
    intro X hx
    obtain ⟨z,hz,k⟩ := wrapped_hit hΦ hx
    refine ⟨z,hz,k,?_⟩
    rw [one_mul]
    refine le_trans ?_ (r.scale X)
    unfold wrapped
    split
    · rw [abs_zero]; exact r.nn X
    · rw [abs_mul]
      exact (mul_le_mul (kap_le _ _ _ _) (r.major _ _ _) (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  refine ⟨m.1,m.2.trans ?_⟩
  rw [one_mul]
  have k := Finset.card_union_le (plane d 0) (plane d u)
  rw [plane_card,plane_card] at k
  exact (Nat.cast_le.mpr k).trans_eq (by push_cast; ring)

theorem cutoff_scale (hu : 1 ≤ u) (h : u ≤ 4*cdiam X) :
    1 ≤ 4 / (u:ℝ) * (1 + (cdiam X:ℝ))^6 := by
  have h0 : (0:ℝ) < u := by exact_mod_cast hu
  have t : (u:ℝ) ≤ 4 * (cdiam X:ℝ) := by exact_mod_cast h
  have a : 1 + (cdiam X:ℝ) ≤ (1 + (cdiam X:ℝ))^6 := by
    simpa using pow_le_pow_right₀ (show 1 ≤ 1 + (cdiam X:ℝ) by simp) (show 1 ≤ 6 by decide)
  rw [div_mul_eq_mul_div,le_div_iff₀ h0]
  linarith

theorem truncated_bound (hΦ : FHG.PotOkM ε Φ) (hu : 1 ≤ u) (d : ℕ) (h : History) :
    Summable (truncated Φ d u h) ∧ |∑' X, truncated Φ d u h X| ≤ 4*(d:ℝ)^2 := by
  obtain ⟨β,r⟩ := envelope hΦ
  have h0 : (0:ℝ) < u := by exact_mod_cast hu
  have m := r.charge (f:=truncated Φ d u h) (block d 0 u) (C:=4 / (u:ℝ)) (by positivity) (by
    intro X hx
    have no : ¬ 4*cdiam X < u := fun g => hx (if_pos g)
    rw [truncated,if_neg no] at hx ⊢
    obtain ⟨hc,p,-⟩ := contribution_info hx
    obtain ⟨z,hz,hs⟩ := share_hit p
    refine ⟨z,Finset.mem_product.2 ⟨hs,Finset.mem_Ico.2 (hc.2.2 z hz)⟩,hz,?_⟩
    rw [← mul_assoc]
    exact (r.cost _).trans (le_mul_of_one_le_left (r.nn X) (cutoff_scale hu (le_of_not_gt no))))
  refine ⟨m.1,m.2.trans_eq ?_⟩
  rw [block_card,sub_zero,Int.toNat_natCast,Nat.cast_mul,Nat.cast_pow]
  field_simp

#print axioms wrapped_hit
#print axioms wrapped_bound
#print axioms cutoff_scale
#print axioms truncated_bound
end FH.P84A

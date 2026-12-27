/-
FH.O87_Cost. Transport of all state rules to the fixed physical slab.
-/
import FH.P84A_Step1
import FH.X_GB
open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate
noncomputable section
namespace FH.O87
open Classical FHG FHGR FHGR.U
local notation "er" => ENNReal.ofReal
/-! The interface for Steps 2–3 can use the physical free slab.
An arbitrary witness of Rules10 has a one-sided comparison to this slab.
The extra cost per interval fits in the existing fee per failure. -/
variable {Z : ℕ → ℝ≥0∞} {L J n : ℕ} {w : ℝ≥0∞}
variable {C c K Z₀ p ℓ T s₂ : ℝ} {a b : ℕ → ℝ}

/-- Use one opening at height 2u. This avoids a thermodynamic limit. -/
theorem compare_free (hC : 0 < C) (hL : 1 ≤ L) (ha : Slab Z L C a)
    {M : ℕ → O10.Sq n} (hb : O10.Transfer M Z L 22) (u : ℕ) (hu : 1 ≤ u) :
    a u ≤ O10.free M u + (3*C+44) * (L:ℝ)^2 := by
  obtain ⟨q, h, y⟩ := FHGR.step1 hC hL ha
  have h2 : 1 ≤ 2*u := by omega
  have hZ := (y u hu).trans (hb.opn _ h2)
  rw [← hb.efree h2, ← Real.exp_add, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le,
      Real.exp_le_exp] at hZ
  push_cast at hZ
  have hS := (hb.slab hL (by norm_num)).sub u u hu hu
  rw [← two_mul] at hS
  have pL : 0 ≤ (L:ℝ)^2 := sq_nonneg _
  linarith only [(h u hu).2, hS, hZ, pL, mul_nonneg hC.le pL]

theorem intervals (hb : ∀ u, 1 ≤ u → a u ≤ b u + K) (us : List ℕ)
    (hp : ∀ u ∈ us, 1 ≤ u) :
    (us.map a).sum ≤ (us.map b).sum + (us.length:ℝ) * K := by
  induction us with
  | nil => simp
  | cons u us ih =>
    have h := ih (fun v hv => hp _ (List.mem_cons_of_mem _ hv))
    have q := hb u (hp u (by simp))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h, q]

theorem lift_states (hs : (L:ℝ)^2 ≤ s₂) (hK : 0 ≤ K)
    (hb : ∀ u, 1 ≤ u → a u ≤ b u + K*(L:ℝ)^2)
    (A : States a Z₀ p ℓ T s₂ C c L J w) :
    Nonempty (States b Z₀ p ℓ T s₂ (C + 4*K) c L J w) := by
  refine ⟨⟨A.α, A.val, A.f, A.r, A.wf, A.a0, A.root, ?_⟩⟩
  intro x
  rcases A.step x with h|h|h
  · exact Or.inl h
  · obtain ⟨hf,us,m,hlen,hpos,ht,hm,hA⟩ := h
    refine Or.inr (Or.inl ⟨hf,us,m,hlen,hpos,ht,hm,hA.trans (Real.exp_le_exp.mpr ?_)⟩)
    have hlen' : (us.length:ℝ) ≤ 4 * (A.f x:ℝ) := by exact_mod_cast hlen
    have t : (us.length:ℝ) * (K*(L:ℝ)^2) ≤ (4 * (A.f x:ℝ)) * (K*s₂) := by
      gcongr
    linarith only [t, intervals hb us hpos]
  · exact Or.inr (Or.inr h)

#print axioms compare_free
#print axioms lift_states
end FH.O87

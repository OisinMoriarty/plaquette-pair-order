/-
  One split with quantitative anchor control. The touched half chosen
  in AGraph has no tangential correction. A change in the raw set
  pays for the general bound on all twelve edges.
-/
import FH.SH_AScale
noncomputable section
namespace FH.QG.SH.A
open FH FH.Fin FH.QG.SH.B Finset
variable {I : Finset Face} {g f : Face} {v : V8} {P : Params} {Q : Box} {lam : Record}
    {x y : ℝ} {u : Face → ℝ} {m : E12 → ℤ} {w : E12 → ℝ}

def anchorsFor (u : Face → ℝ) (w : E12 → ℝ) (v : V8) (f : Face) :=
  if tch v f then u f else uF w v f

theorem abs_internal (w : E12 → ℝ) (v : V8) (f : Face) :
    |uF w v f| = |w (spoke v (axis f))| := by cases f <;> simp [uF, spoke, axis]

theorem Anchors.mono (h : Anchors I u x) (hs : x ≤ y) : Anchors I u y := by
  have h0 := θ_one I
  exact ⟨fun f h' => (h.bound f h').trans (mul_le_mul_of_nonneg_left hs (by linarith)),
    fun f h' h'' => (h.along f h' h'').trans (mul_le_mul_of_nonneg_left hs (by linarith))⟩

structure Control (P : Params) (Q : Box) (lam : Record) (I : Finset Face) (u : Face → ℝ)
    (x : ℝ) : Prop where
  big : Big Q
  rg : Rg Q lam
  net : netCount Q lam = 0
  pos : 0 < Q.s
  nn : 0 ≤ x
  one : 1 ≤ x * (Q.s / 2)^2
  anchor : Anchors I u x
  raw : ∀ v f, tch v f → f ∈ I → |flux P Q lam (quarter v f)| ≤ x * (Q.s / 2)^2
  std : ∀ v f, tch v f → f ∉ I → |flux P Q lam (quarter v f)| ≤ |u f| * (Q.s / 2)^2 + 4

def maxY (I : Finset Face) (x : ℝ) (Q : Box) := 16 * θ I * x * (Q.s / 2)^2 + 4

namespace Control
variable (h : Control P Q lam I u x)
include h
theorem one_θ : 1 ≤ θ I * x * (Q.s / 2)^2 := by
  rw [mul_assoc]
  exact one_le_mul_of_one_le_of_one_le (θ_one I) h.one

theorem bound (v : V8) (f : Face) (hv : tch v f) :
    |flux P Q lam (quarter v f)| ≤ maxY I x Q := by
  unfold maxY
  by_cases hf : f ∈ I
  · refine (h.raw v f hv hf).trans ?_
    have hm : x ≤ 16 * θ I * x := le_mul_of_one_le_left h.nn (by linarith [θ_one I])
    exact (mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (le_add_of_nonneg_right (by norm_num))
  · exact (h.std v f hv hf).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (h.anchor.bound f hf) (sq_nonneg _)) _)

theorem small_res (he : junior I v = I) :
    |(dem Q lam v : ℝ) - out (bias P Q) v| ≤ 3 * (θ I * x * (Q.s / 2)^2 + 4) := by
  refine residual h.big h.rg (fun f hv => ?_)
  by_cases hf : f ∈ I
  · have hm := le_mul_of_one_le_left h.nn (θ_one I)
    exact (h.raw v f hv hf).trans
      ((mul_le_mul_of_nonneg_right hm (sq_nonneg _)).trans (le_add_of_nonneg_right (by norm_num)))
  · have ho : f.opp ∉ I := fun hh => opp_dark hv (lit he hh)
    exact (h.std v f hv hf).trans (add_le_add_right
      (mul_le_mul_of_nonneg_right (h.anchor.along f hf ho) (sq_nonneg _)) _)

variable (hg : g ∈ I) (hc : Controlled g (dem Q lam) (bias P Q) m)
    (hm : ∀ e, |w e| = |(m e : ℝ) - bias P Q e| / (Q.s / 2)^2)
include hc hm
theorem gross (e : E12) : |w e| ≤ 512 * θ I * x := by
  rw [hm, div_le_iff₀ (by have := h.pos; positivity)]
  refine (hc.gross e).trans ?_
  have hh := sum_le_sum fun v (_ : v ∈ (univ : Finset V8)) => residual h.big h.rg (h.bound v)
  rw [sum_const, card_univ] at hh
  simp only [Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, maxY] at hh
  push_cast at hh
  linarith only [hh, h.one_θ]

include hg
theorem inner (he : junior I v = I) (f : Face) :
    |uF w v f| ≤ 16 * θ I * x ∧
      (¬ tch v f → f.opp ∉ I → |uF w v f| ≤ θ I * x) := by
  rw [abs_internal, hm]
  have hw : 0 < (Q.s / 2)^2 := by have := h.pos; positivity
  have hv := lit he hg
  have hh := hc.inner v hv (axis f)
  dsimp only at hh
  refine ⟨(div_le_iff₀ hw).2 ?_, fun hf ho => (div_le_iff₀ hw).2 ?_⟩
  · split at hh
    · linarith only [hh, h.one_θ, h.small_res he]
    · linarith only [hh, h.one_θ]
  · rw [if_neg (show axis f ≠ axis g from fun e => ho ((opp_of_axis hf hv e).symm ▸ hg))] at hh
    linarith only [hh, h.one_θ]

theorem child (v : V8) : Anchors (junior I v) (anchorsFor u w v) x := by
  by_cases he : junior I v = I
  · rw [he]
    constructor
    · intro f hf
      rw [anchorsFor]
      split
      · exact h.anchor.bound f hf
      · exact (h.inner hg hc hm he f).1
    · intro f hf ho
      rw [anchorsFor]
      split
      · exact h.anchor.along f hf ho
      next ht => exact (h.inner hg hc hm he f).2 ht ho
  have along (f : Face) (hf : f ∉ junior I v) :
      |anchorsFor u w v f| ≤ θ (junior I v) * x := by
    have hθ := θ_shift (junior_sub I v) he
    rw [anchorsFor]
    split
    next ht =>
      have hnf : f ∉ I := fun h' => hf (mem_junior.2 ⟨h', ht⟩)
      refine (h.anchor.bound f hnf).trans (mul_le_mul_of_nonneg_right ?_ h.nn)
      linarith only [hθ, θ_one I]
    · rw [abs_internal]
      refine (h.gross hc hm _).trans (mul_le_mul_of_nonneg_right ?_ h.nn)
      linarith only [hθ, θ_one I]
  exact ⟨fun f hf => (along f hf).trans (mul_le_mul_of_nonneg_right
    (by linarith only [θ_one (junior I v)]) h.nn), fun f hf _ => along f hf⟩

end Control

theorem controlled_data (h : Control P Q lam I u x) (hi : I.Nonempty) (J : ℕ) :
    ∃ m N M w, Dat P Q lam J m N M w (maxY I x Q) ∧
      (∀ e, |w e| ≤ large * x) ∧ ∀ v, Anchors (junior I v) (anchorsFor u w v) x := by
  obtain ⟨g,hg⟩ := hi
  obtain ⟨m,N,M,w,D,hc,hm⟩ := data g h.big h.rg h.pos h.net h.bound J
  refine ⟨m,N,M,w,D,fun e => ?_,h.child hg hc hm⟩
  refine (h.gross hc hm e).trans (mul_le_mul_of_nonneg_right ?_ h.nn)
  linarith only [θ_one I, θ_large I]

#print axioms controlled_data
end FH.QG.SH.A

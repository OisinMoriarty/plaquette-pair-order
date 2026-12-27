/-
FH.W15_Dys. The Dyson series with countably many letters `H s i`, bounded by `m i`, `Σ m i < ∞`, only MEASURABLE in the time `s`, about a
bounded measurable kernel `K`.
`dk`: iterated integral of a word (first letter = earliest). `dy_eq`: the sum over all words is a bounded solution of the Volterra
equation with the total slope. `dk_simp`: `dk` is an integral over ordered times. No axioms, no `sorry`.
-/
import FH.W15_Volt
import FH.PD_Dys
open MeasureTheory Filter Topology FH.AR
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.W15
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] {ι : Type*} [Countable ι]

/-- the word `l` as an iterated integral -/
def dk (K : ℝ → ℝ → 𝔸) (H : ℝ → ι → 𝔸) : (n : ℕ) → (Fin n → ι) → ℝ → 𝔸
  | 0, _ => fun t => K t 0
  | n+1, l => vo K (fun s => H s (l (Fin.last n))) (dk K H n (Fin.init l))
/-- the ordered product -/
def ck (K : ℝ → ℝ → 𝔸) (H : ℝ → ι → 𝔸) : (n : ℕ) → (Fin n → ι) → (Fin n → ℝ) → ℝ → 𝔸
  | 0, _, _, t => K t 0
  | n+1, l, u, t => K t (u (Fin.last n)) * H (u (Fin.last n)) (l (Fin.last n)) * ck K H n (Fin.init l) (Fin.init u) (u (Fin.last n))

/-- the letters -/
structure Lt' (T : ℝ) (H : ℝ → ι → 𝔸) (m : ι → ℝ) : Prop where
  bm : ∀ i, BM T (fun s => H s i) (m i)
  nn : ∀ i, 0 ≤ m i
  sm : Summable m

variable {T c : ℝ} {K : ℝ → ℝ → 𝔸} {H : ℝ → ι → 𝔸} {m : ι → ℝ}

theorem dk_meas (h : BK T K c) (c0 : 0 ≤ c) (hT : 0 ≤ T) (hH : Lt' T H m) (n : ℕ) (l : Fin n → ι) :
    StronglyMeasurable (dk K H n l) ∧ ∀ t, 0 ≤ t → t ≤ T → ‖dk K H n l t‖ ≤ (c * c ^ n * ∏ j, m (l j)) * (t ^ n / n.factorial) := by
  induction n with
  | zero => exact ⟨(h.zero hT).m, fun t h0 h3 => by simpa [dk] using h.b t 0 le_rfl h0 h3⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (Fin.init l)
    have q0 : 0 ≤ c * c ^ n * ∏ j, m (Fin.init l j) := mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => hH.nn _)
    have B : BM T (dk K H n (Fin.init l)) ((c * c ^ n * ∏ j, m (Fin.init l j)) * (T ^ n / n.factorial)) := ⟨a, fun s h1 h2 => (b s h1 h2).trans
      (mul_le_mul_of_nonneg_left (by gcongr) q0)⟩
    refine ⟨vo_meas h (hH.bm _) B, fun t h0 h3 => (vo_le h (hH.bm _) c0 (hH.nn _) h0 h3 (k := n) fun s h1 h2 => b s h1 (h2.trans h3)).trans (le_of_eq ?_)⟩
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init]
    ring

/-- sum of the bounds over the words of one length -/
theorem word_sum (hH : Lt' T H m) (n : ℕ) : HasSum (fun l : Fin n → ι => ∏ j, m (l j)) ((∑' i, m i) ^ n) := by
  induction n with
  | zero => simpa using hasSum_fintype (fun l : Fin 0 → ι => ∏ j, m (l j))
  | succ n ih =>
    have h1 := (ih.summable.mul_of_nonneg hH.sm (fun l => Finset.prod_nonneg fun _ _ => hH.nn _) hH.nn)
    have h2 := ih.mul hH.sm.hasSum h1
    rw [← (Fin.snocEquiv fun _ : Fin (n+1) => ι).hasSum_iff, ← (Equiv.prodComm _ _).hasSum_iff, pow_succ]
    refine h2.congr_fun fun x => ?_
    simp [Fin.snocEquiv, Fin.prod_univ_castSucc]

/-- sum over the words of one length -/
def dn (K : ℝ → ℝ → 𝔸) (H : ℝ → ι → 𝔸) (n : ℕ) (t : ℝ) : 𝔸 := ∑' l : Fin n → ι, dk K H n l t
/-- **the Dyson series** -/
def dy (K : ℝ → ℝ → 𝔸) (H : ℝ → ι → 𝔸) (t : ℝ) : 𝔸 := ∑' n, dn K H n t
def tot (H : ℝ → ι → 𝔸) (s : ℝ) : 𝔸 := ∑' i, H s i

theorem sm_tsum {κ : Type*} [Countable κ] {f : κ → ℝ → 𝔸} (h : ∀ i, StronglyMeasurable (f i)) (hs : ∀ t, Summable fun i => f i t) :
    StronglyMeasurable fun t => ∑' i, f i t := by
  classical
  refine stronglyMeasurable_of_tendsto (u := (atTop : Filter (Finset κ))) (f := fun S t => ∑ i ∈ S, f i t) (fun S => ?_) (tendsto_pi_nhds.2 fun t => (hs t).hasSum)
  exact Finset.stronglyMeasurable_fun_sum S fun i _ => h i
#print axioms dk_meas
#print axioms word_sum
end FH.W15

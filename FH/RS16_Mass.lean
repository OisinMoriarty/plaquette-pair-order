/-
A lower bound for inserting a scheduled list into a labelled integral. This adapts R7.ker_ge, allowing countably many forbidden times and arbitrary integrands.
-/
import FH.RS16_Program
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.RS16
open FH FH.R7 Classical
variable {Q : Box} {R S : Finset Site} {x y z : Site} {w v u : Word} {d n k p : ℕ}

open FH.HX.Sh
local notation "er" => ENNReal.ofReal
variable {a b c t g : ℝ} {P : Params} {π : List Timed} {req : List (ℝ × Unit1)}
    {G : Multiset (ℝ × FreeEvent) → ℝ≥0∞} {K : ℝ≥0∞}

variable {B : Set ℝ}

def Pays (P : Params) (g a b : ℝ) (R : Finset Site) (w v : Word) (pres : List Timed)
    (N : ℕ) (B : Set ℝ) (K : ℝ≥0∞) (G : Multiset (ℝ × FreeEvent) → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent),
    ts ∈ Sx a b n → (∀ i, ts i ∉ B) → (∀ i, (ev i).ok R) → n ≤ N →
    run (allActs pres ts ev) w = some v →
      K * er (∏ i, amplitude P g (ev i)) ≤ G (ms ts ev)

theorem mass (P : Params) (hg : 0 ≤ g) {pres : List Timed} (p : List It)
    (hp : pres.Perm (acs p)) (ho : p.Pairwise blt)
    (hin : ∀ q ∈ frs p, a ≤ q.2.1 ∧ q.2.1 ≤ q.2.2 ∧ q.2.2 ≤ b)
    (hok : ∀ q ∈ frs p, q.1.ok R) (hr : runI p w = some v) (hB : B.Countable)
    (hn' : (frs p).length ≤ k) (pay : Pays P g a b R w v pres k B K G) :
    K * er (((frs p).map fun q => amplitude P g q.1 * (q.2.2 - q.2.1)).prod) ≤ J a b G := by
  classical
  set n := (frs p).length with hn
  set F : Fin n → FreeEvent × ℝ × ℝ := fun i => (frs p)[i] with hF
  have fm : ∀ i, F i ∈ frs p := fun i => List.getElem_mem _
  set ev : Fin n → FreeEvent := fun i => (F i).1
  set S : Set (Fin n → ℝ) := Set.pi Set.univ fun i => Set.Ioo (F i).2.1 (F i).2.2 with hS
  have amp0 : ∀ e, 0 ≤ amplitude P g e := fun e => by
    have := P.hτ; cases e <;> simp only [amplitude] <;> positivity
  have fa : ∀ ts ∈ S, List.Forall₂ InT (frs p) (List.ofFn ts) := fun ts h => by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [hn], fun i h1 h2 => ?_⟩
    have := h ⟨i, h1⟩ (Set.mem_univ _)
    simpa [hF, InT] using this
  have sub : S ⊆ Sx a b n := fun ts h => by
    refine ⟨?_, fun i => ?_⟩
    · have := frs_lt p _ (fa ts h) ho
      rw [List.pairwise_ofFn] at this; exact fun i j hij => this hij
    · have h1 := h i (Set.mem_univ _); have h2 := hin _ (fm i)
      exact ⟨h2.1.trans_lt h1.1, h1.2.trans_le h2.2.2⟩
  have eqL : ∀ ts ∈ S, allActs pres ts ev = inst p (List.ofFn ts) := fun ts h => by
    have f := fa ts h
    refine FH.R3.chron_eq ((inst_perm p _ f).trans (hp.symm.append (List.Perm.of_eq ?_))) (inst_lt p _ f ho)
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => ?_
    simp [ev, hF, mkT]
  have vol : volume S = ENNReal.ofReal (∏ i, ((F i).2.2 - (F i).2.1)) := by
    rw [hS, Real.volume_pi_Ioo, ENNReal.ofReal_prod_of_nonneg fun i _ => by have := hin _ (fm i); linarith]
  have prod : ∀ f : FreeEvent × ℝ × ℝ → ℝ, ((frs p).map f).prod = ∏ i, f (F i) := fun f => by
    rw [← List.prod_ofFn]; congr 1
    refine List.ext_getElem (by simp [hn]) fun i h1 h2 => by simp [hF]
  calc _ = K * er (∏ i, amplitude P g (ev i)) * volume S := by
        rw [vol,mul_assoc,← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ => amp0 _),prod,Finset.prod_mul_distrib]
    _ = ∫⁻ _ in S, K * er (∏ i, amplitude P g (ev i)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ ts in S, G (ms ts ev) := by
      refine lintegral_mono_ae ((ae_restrict_iff' (MeasurableSet.univ_pi fun _ => measurableSet_Ioo)).2 ?_)
      filter_upwards [ne_ae' (l := n) hB] with ts ht hs
      refine pay n ts ev (sub hs) ht (fun i => hok _ (fm i)) hn' ?_
      rw [eqL ts hs,run_inst p _ _ (fa ts hs)]
      exact hr
    _ ≤ ∫⁻ ts in Sx a b n, G (ms ts ev) := lintegral_mono_set sub
    _ ≤ ∑' ev : Fin n → FreeEvent, ∫⁻ ts in Sx a b n, G (ms ts ev) := ENNReal.le_tsum ev
    _ ≤ _ := ENNReal.le_tsum n
#print axioms mass
end FH.RS16

/-
Pay for the two arbitrary boundary words once. The cost is the logarithm of at most 16 choices per core site.
-/
import FH.RS16_Translate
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

variable {B : Set ℝ} {h U Y : ℝ}

variable {F : Frame Q d} {o : Site} {j : ℤ} {U : Box} {e : FreeEvent}

open FH.HX.Cu FH.R4
variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {D Cq Ce : ℝ}

variable {m l : ℕ} {ct : Fin m → ℝ} {ce : Fin m → FreeEvent}
    {ot : Fin l → ℝ} {oe : Fin l → FreeEvent}

variable {st : Fin k → ℝ} {se : Fin k → FreeEvent}

variable {P : Params} {z₀ : ℝ} {β : Fin 3 → ℝ} {Φ : Potential}

variable {M : FHG.Model} {A : FHG.Fix3} {q : FHG.Par} {μ ρ : ℝ}

abbrev PairWords (Q : Box) :=
  {w : Word × Word // ∀ x, x ∉ Q.sites → w.1 x = .e ∧ w.2 x = .e}

def restrictPair (Q : Box) (p : PairWords Q) : Q.sites → Letter × Letter :=
  fun x => (p.1.1 x,p.1.2 x)
theorem restrictPair_inj (Q : Box) : Function.Injective (restrictPair Q) := by
  intro p r e
  have eq : ∀ x, (p.1.1 x,p.1.2 x) = (r.1.1 x,r.1.2 x) := by
    intro x
    by_cases hx : x ∈ Q.sites
    · exact congrFun e ⟨x,hx⟩
    rw [(p.2 x hx).1,(p.2 x hx).2,(r.2 x hx).1,(r.2 x hx).2]
  exact Subtype.ext (Prod.ext (funext fun x => (Prod.mk.inj (eq x)).1)
    (funext fun x => (Prod.mk.inj (eq x)).2))

theorem pay_words (Q : Box) (W : PairWords Q → ℝ≥0∞)
    (h : ∀ p, W p ≤ K) :
    ∑' p, W p ≤ er (Real.exp (Q.sites.card * Real.log 16)) * K := by
  letI : Fintype (PairWords Q) := Fintype.ofInjective _ (restrictPair_inj Q)
  have c := Fintype.card_le_of_injective _ (restrictPair_inj Q)
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,
       show Fintype.card Letter = 4 by decide] at c
  rw [tsum_fintype]
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun p _ => h p)) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.exp_nat_mul,Real.exp_log (by norm_num),
    ENNReal.ofReal_pow (by norm_num)]
  refine mul_le_mul_of_nonneg_right ?_ (zero_le K)
  norm_num
  exact_mod_cast c

def unmarked (M : FHG.Model) (A : FHG.Fix3) (q : FHG.Par) (μ D : ℝ) : Potential :=
  fun X h => FHG.Pref M A q μ D X h []

theorem words (bound : ∀ w v, Fixed (FHG.prm M A q μ ρ) z₀ β (unmarked M A q μ D)
    Q w v D Cq Ce ≤ K) :
    FHGR.coreInt M A q μ ρ D z₀ β Q (FHGR.EvE Q D Cq Ce) ≤
      er (Real.exp (Q.sites.card * Real.log 16)) * K := by
  refine pay_words _ _ (fun p => le_trans ?_ (bound p.1.1 p.1.2))
  refine ENNReal.tsum_le_tsum (fun n => ENNReal.tsum_le_tsum (fun ev => ?_))
  refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas Q.t0 Q.t1 n)).2
    (Eventually.of_forall (fun ts h => ?_)))
  split
  · rename_i e
    have a : Cross Q ts ev := ⟨h,e.1⟩
    rw [if_pos (And.intro e.1 (a.budget e.2))]
    apply mul_le_mul_of_nonneg_left _ (zero_le _)
    unfold FHGR.Zu FHG.ZoF FHG.kernelF
    simp only [mul_one,a.timed p.1.1 p.1.2]
    exact le_rfl
  exact zero_le _
#print axioms words
end FH.RS16

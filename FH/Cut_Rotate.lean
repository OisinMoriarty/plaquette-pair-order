/-
One-sided change of variables with an arbitrary ordinary majorant. Measurability
is required only for the torus minorant, allowing arbitrary ordinary test flags.
-/
import FH.Proof_Arc
import FH.R6_Kq
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)

open FH.HX.Sh
variable {E : Type}

theorem md_clock (Q : Box) {t : ℝ} (ht : t ∈ Set.Ioo 0 (J:ℝ)) :
    md J (liftClock Q J t) = t := by
  obtain ⟨k,hk⟩ := md_ex (J:=J) (liftClock Q J t)
  obtain ⟨j,hj⟩ := clock_mod (J:=J) Q t
  have hm := md_pos (J:=J) (liftClock Q J t)
  refine period_unique hk (j:=-j) ?_ ?_ ?_
  all_goals push_cast; linarith [hm.1,hm.2,ht.1,ht.2]

def back (Q : Box) (J : ℕ) (F : ∀ n, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞)
    (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → E) : ℝ≥0∞ :=
  if liftClock Q J ∘ (md J ∘ ts) = ts then up F (ms (md J ∘ ts) ev) else 0

theorem back_meas (Q : Box) (J : ℕ) [NeZero J]
    {F : ∀ n, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞}
    (hF : ∀ n ev, Measurable fun ts => F n ts ev) (n : ℕ) (ev : Fin n → E) :
    Measurable fun ts => back Q J F n ts ev := by
  have m : Measurable fun ts : Fin n → ℝ => md J ∘ ts :=
    measurable_pi_lambda _ fun i => md_m.comp (measurable_pi_apply i)
  have l : Measurable fun ts : Fin n → ℝ => liftClock Q J ∘ (md J ∘ ts) :=
    measurable_pi_lambda _ fun i => (clock_meas Q J).comp
      (md_m.comp (measurable_pi_apply i))
  exact Measurable.ite (measurableSet_eq_fun l measurable_id) ((up_meas F hF n ev).comp m)
    measurable_const

theorem back_lift (Q : Box) (J : ℕ) [NeZero J]
    (F : ∀ n, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞)
    (ev : Fin n → E) (ht : ts ∈ Ti Q J n) :
    up (back Q J F) (ms (liftClock Q J ∘ ts) ev) = F n ts ev := by
  have inj : Function.Injective (liftClock Q J ∘ ts) :=
    fun i j he => ht.1.2.injective (clock_inj Q (ht.1.1 i) (ht.1.1 j) he)
  obtain ⟨σ,hσ,_⟩ := sort_unique inj
  have he : md J ∘ (liftClock Q J ∘ ts) ∘ σ = ts ∘ σ :=
    funext fun i => md_clock Q (ht.1.1 (σ i))
  rw [← ms_equiv σ _ ev,up_eq _ _ hσ,back,he,if_pos (show liftClock Q J ∘ ts ∘ σ = (liftClock Q J ∘ ts) ∘ σ from rfl),ms_equiv,up_eq _ _ ht.1.2]

theorem back_le (Q : Box) (J : ℕ)
    (F W : ∀ n, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞)
    (h : ∀ n ts ev, F n ts ev ≤ up W (ms (liftClock Q J ∘ ts) ev))
    (ev : Fin n → E) (ht : StrictMono ts) :
    back Q J F n ts ev ≤ W n ts ev := by
  unfold back
  split_ifs with he
  · refine iSup_le fun n' => iSup_le fun ts' => iSup_le fun ev' => iSup_le fun ⟨_,he'⟩ => ?_
    have hh := congrArg (Multiset.map fun z : ℝ × E => (liftClock Q J z.1,z.2)) he'
    unfold ms at hh
    rw [Multiset.map_map,Multiset.map_map] at hh
    change ms (liftClock Q J ∘ ts') ev' = ms (liftClock Q J ∘ (md J ∘ ts)) ev at hh
    rw [he] at hh
    exact (h _ _ _).trans (le_of_eq (by rw [hh,up_eq _ _ ht]))
  · exact zero_le _

theorem rotate_le [Countable E] (hl : Q.len < J)
    (F W : ∀ n, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞)
    (hF : ∀ n ev, Measurable fun ts => F n ts ev)
    (h : ∀ n ts ev, F n ts ev ≤ up W (ms (liftClock Q J ∘ ts) ev)) (n : ℕ) :
    (∑' ev : Fin n → E, ∫⁻ ts in Ti Q J n, F n ts ev) ≤
      ∑' ev : Fin n → E, ∫⁻ ts in simplex Q n, W n ts ev := by
  refine le_trans (le_of_eq (Eq.trans ?_ (rotate_ord hl (back Q J F) (back_meas Q J hF) n))) ?_
  · exact tsum_congr fun ev => setLIntegral_congr_fun (Ti_meas Q n) fun _ ht =>
      (back_lift Q J F ev ht).symm
  · refine ENNReal.tsum_le_tsum fun ev => lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (Sx_meas Q.t0 Q.t1 n)] with ts ht
    exact back_le Q J F W h ev ht.1

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.rotate_le


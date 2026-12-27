/-
Reverse comparison across the ordered clocks. Only the torus function is assumed
measurable. The excluded ordinary times are the seam and the exterior timestamps.
-/
import FH.Cut_Lift
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Marked
open FH.R6 FH.RiskH.Bridge Classical
open FHG (er)
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {Q : Box} {g : ℝ} {V : CbB d J} {e : ExB d J}
variable {n : ℕ} {ts : Fin n → ℝ} {ev : Fin n → Ev0 V.1} {w : SeamW V.1 J d}
variable {σ : Equiv.Perm (Fin n)} {x : Site}
open FH.R4 (En chain TV Srt)
variable {U : List Timed} {f : FHG.FreeList → ℝ≥0∞} {φ : History → ℝ} {H : Hs d → ℝ≥0∞}
open FH.HX.Sh

variable {E : Type}

theorem clock_md (hl : Q.len < J) {t : ℝ} (ht : t ∈ Set.Ioo Q.t0 Q.t1)
    (hp : md J t ∈ Set.Ioo 0 (J:ℝ)) : liftClock Q J (md J t) = t := by
  obtain ⟨k,hk⟩ := md_ex (J:=J) t
  obtain ⟨j,hj⟩ := clock_mod (J:=J) Q (md J t)
  have hb := clock_bounds Q hp
  refine period_unique hj (j:=-k) ?_ ?_ ?_
  all_goals
    push_cast
    unfold Box.t1 at ht
    linarith [hb.1,hb.2,ht.1,ht.2]

def banned (Q : Box) (e : ExB d J) : Set ℝ :=
  Set.range (fun k : ℤ => (J:ℝ) * k) ∪ Set.range (liftClock Q J ∘ e.2.2.1.2)

omit [NeZero J] in
theorem banned_countable (Q : Box) (e : ExB d J) : (banned Q e).Countable :=
  (Set.countable_range _).union (Set.countable_range _)

theorem lift_repr (hl : Q.len < J) (ht : ts ∈ simplex Q n)
    (ha : ∀ i, ts i ∉ banned Q e) (ev : Fin n → E) :
    ∃ (t : Fin n → ℝ) (a : Fin n → E), t ∈ Ti Q J n ∧ Fresh e t ∧
      ms (liftClock Q J ∘ t) a = ms ts ev := by
  let u := md J ∘ ts
  have p (i : Fin n) : u i ∈ Set.Ioo 0 (J:ℝ) := by
    obtain ⟨h1,h2⟩ := md_pos (J:=J) (ts i)
    refine ⟨h1.lt_of_ne ?_,h2⟩
    intro he
    obtain ⟨k,hk⟩ := md_ex (J:=J) (ts i)
    exact ha i (.inl ⟨-k,by push_cast; linarith⟩)
  have h : liftClock Q J ∘ u = ts := funext fun i => clock_md hl (ht.2 i) (p i)
  have hi : Function.Injective u := Function.Injective.of_comp
    (f:=liftClock Q J) (by rw [h]; exact ht.1.injective)
  obtain ⟨σ,hσ,_⟩ := sort_unique hi
  refine ⟨u ∘ σ,ev ∘ σ,⟨⟨fun i => p (σ i),hσ⟩,fun i => ?_⟩,?_,?_⟩
  · apply (clock_iff hl (p (σ i))).mpr
    change (liftClock Q J ∘ u) (σ i) ∈ Set.Ioo Q.t0 Q.t1
    rw [h]
    exact ht.2 (σ i)
  · intro i a ha' he
    obtain ⟨j,rfl⟩ := mem_acs'.mp ha'
    exact ha (σ i) (.inr ⟨j,(congrArg (liftClock Q J) he.symm).trans (congrFun h (σ i))⟩)
  · change ms ((liftClock Q J ∘ u) ∘ σ) (ev ∘ σ) = _
    rw [h,ms_equiv]

theorem back_ge (hl : Q.len < J)
    (F W : ∀ n, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞)
    (h : ∀ n ts ev, ts ∈ Ti Q J n → Fresh e ts → up W (ms (liftClock Q J ∘ ts) ev) ≤ F n ts ev)
    (ev : Fin n → E) (ht : ts ∈ simplex Q n) (ha : ∀ i, ts i ∉ banned Q e) :
    W n ts ev ≤ back Q J F n ts ev := by
  obtain ⟨u,a,h1,h2,h3⟩ := lift_repr hl ht ha ev
  rw [← up_eq W ev ht.1,← up_eq (back Q J F) ev ht.1,← h3,back_lift Q J F a h1]
  exact h _ _ _ h1 h2

theorem rotate_ge [Countable E] (hl : Q.len < J)
    (F W : ∀ n, (Fin n → ℝ) → (Fin n → E) → ℝ≥0∞)
    (hF : ∀ n ev, Measurable fun ts => F n ts ev)
    (h : ∀ n ts ev, ts ∈ Ti Q J n → Fresh e ts → up W (ms (liftClock Q J ∘ ts) ev) ≤ F n ts ev)
    (n : ℕ) :
    (∑' ev : Fin n → E, ∫⁻ ts in simplex Q n, W n ts ev) ≤
      ∑' ev : Fin n → E, ∫⁻ ts in Ti Q J n, F n ts ev := by
  refine le_trans ?_ (le_of_eq ((rotate_ord hl (back Q J F) (back_meas Q J hF) n).symm.trans ?_))
  · refine ENNReal.tsum_le_tsum fun ev => lintegral_mono_ae ?_
    filter_upwards [ae_restrict_mem (Sx_meas Q.t0 Q.t1 n),
      ae_restrict_of_ae (ne_ae' (l:=n) (banned_countable Q e))] with ts ht ha
    exact back_ge hl F W h ev ht ha
  · exact tsum_congr fun ev => setLIntegral_congr_fun (Ti_meas Q n) fun _ ht =>
      back_lift Q J F ev ht

end FH.RiskH.Marked
#print axioms FH.RiskH.Marked.rotate_ge


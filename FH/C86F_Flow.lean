/-
H.4. Select one oriented, half-integral current for every charge change.
Bonds are FH.P.Bd. A positive value runs from bfs to bsn. The choice
depends on the assigned set and the charge change alone. In particular
it is made before any decomposition into directed summands or time bins.
-/
import FH.R6_Flw

open FH.HI FH.P FH.PA FH.R6
noncomputable section
namespace FH.C86F

variable {s : FHG.Shape} {X : Finset s.V} {d : ℕ} {c : s.V → ℤ}

/-- Integral flux in electron units, certified on *all* sites. -/
structure Cert (X : Finset s.V) (d : ℕ) (c : s.V → ℤ) (f : Bd s → ℤ) : Prop where
  inside : ∀ e, f e ≠ 0 → bfs e ∈ X ∧ bsn e ∈ X
  cost : ∑ e, (f e).natAbs ≤ d
  balance : ∀ x, dv f x = c x

theorem cert_iff : FW X d c ↔ ∃ f, Cert X d c f := by
  constructor
  · rintro ⟨f, i, b, q⟩
    exact ⟨f, i, b, q⟩
  · rintro ⟨f, i, b, q⟩
    exact ⟨f, i, b, q⟩

theorem Cert.zero : Cert X d 0 0 := by
  refine ⟨fun _ h => (h rfl).elim, by simp, fun x => ?_⟩
  simp [dv]

theorem Cert.neg {f : Bd s → ℤ} (h : Cert X d c f) : Cert X d (-c) (-f) := by
  refine ⟨fun e he => h.inside e (by simpa using he), by simpa using h.cost, fun x => ?_⟩
  rw [Pi.neg_apply, ← h.balance]
  have neg (p : Bd s → Prop) [DecidablePred p] :
      (∑ e, if p e then -f e else 0) = -∑ e, if p e then f e else 0 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun e _ => by split <;> simp
  simp only [dv, Pi.neg_apply, neg]
  ring

open Classical in
/-- Use the least feasible mass. The value on an impossible demand is irrelevant. -/
private def pick (X : Finset s.V) (c : s.V → ℤ) : Bd s → ℤ :=
  if h : ∃ k, FW X k c then (cert_iff.mp (Nat.find_spec h)).choose else 0

private theorem pick_spec (h : FW X d c) : Cert X d c (pick X c) := by
  classical
  have hex : ∃ k, FW X k c := ⟨d, h⟩
  rw [pick, dif_pos hex]
  have hf := (cert_iff.mp (Nat.find_spec hex)).choose_spec
  exact ⟨hf.inside, hf.cost.trans (Nat.find_min' hex h), hf.balance⟩

/-- Pick a nonzero coordinate from the *absolute* demand, so its location
does not change on reversal. No global ordering of the site basis is needed. -/
private def pivot {V : Type} (a : V → ℕ) (h : ∃ x, a x ≠ 0) : V := h.choose

open Classical in
private def positive {V : Type} (c : V → ℤ) : Prop :=
  if h : ∃ x, (c x).natAbs ≠ 0 then 0 < c (pivot (fun x => (c x).natAbs) h) else False

private theorem positive_neg {V : Type} {c : V → ℤ} (h : c ≠ 0) :
    positive (-c) ↔ ¬ positive c := by
  classical
  have he : ∃ x, (c x).natAbs ≠ 0 := by
    by_contra! hn
    exact h (funext fun x => Int.natAbs_eq_zero.mp (hn x))
  have hz : c (pivot (fun x => (c x).natAbs) he) ≠ 0 :=
    fun hc => he.choose_spec (by change (c (pivot _ he)).natAbs = 0; rw [hc]; rfl)
  simp only [positive, Pi.neg_apply, Int.natAbs_neg, dif_pos he, neg_pos, not_lt]
  exact ⟨le_of_lt, fun hle => lt_of_le_of_ne hle hz⟩

open Classical in
/-- An odd choice. A zero demand always gets zero, even if a particular
hop expansion runs around a nontrivial cycle. -/
def route (X : Finset s.V) (c : s.V → ℤ) : Bd s → ℤ :=
  if c = 0 then 0 else if positive c then pick X c else -pick X (-c)

theorem route_zero : route X 0 = 0 := by simp [route]

theorem route_neg : route X (-c) = -route X c := by
  classical
  by_cases hz : c = 0
  · simp [hz, route_zero]
  simp only [route, neg_eq_zero, if_neg hz, neg_neg, positive_neg hz]
  by_cases h : positive c <;> simp [h]

theorem route_spec (h : FW X d c) : Cert X d c (route X c) := by
  classical
  by_cases hz : c = 0
  · rw [hz, route_zero]
    exact .zero
  rw [route, if_neg hz]
  split
  · exact pick_spec h
  · have hn : FW X d (-c) := h.neg
    simpa only [neg_neg] using (pick_spec hn).neg

/-- Incoming minus outgoing, in pair units. -/
def divJ (j : Bd s → ℝ) (x : s.V) : ℝ :=
  (∑ e, if bsn e = x then j e else 0) - (∑ e, if bfs e = x then j e else 0)

/-- Exact summation by parts on the actual finite bonds, including wraps. -/
theorem divJ_row (j : Bd s → ℝ) (g : s.V → ℝ) :
    ∑ x, g x * divJ j x = ∑ e, (g (bsn e) - g (bfs e)) * j e := by
  simp only [divJ, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, sub_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun x e => g x * (if bfs e = x then j e else 0))]
  simp [mul_ite]

/-- Pair units. The microscopic factor 1/2 is needed even on a failed site. -/
def half (f : Bd s → ℤ) (e : Bd s) : ℝ := (f e : ℝ) / 2

theorem divJ_half (f : Bd s → ℤ) (x : s.V) : divJ (half f) x = (dv f x : ℝ) / 2 := by
  unfold divJ half dv
  push_cast
  rw [sub_div, Finset.sum_div, Finset.sum_div]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro e _ <;> split <;> simp

theorem half_cost (f : Bd s → ℤ) :
    ∑ e, |half f e| = ((∑ e, (f e).natAbs : ℕ) : ℝ) / 2 := by
  rw [Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp [half, abs_div, Int.cast_abs]

/-- Twice the change in the sum of the two `nF` charges. -/
def delta {D : Local} (b : SBas D) (β α : s.V → b.Λ) (x : s.V) : ℤ :=
  (b.nu' (β x) + b.nd' (β x)) - (b.nu' (α x) + b.nd' (α x))

variable {D : Local} {b : SBas D} {l : Lt s} {β α : s.V → b.Λ}

/-- The current for the site-basis matrix entry with row β and column α.
Any two letters on the same assigned set use exactly the same choice. -/
def current (b : SBas D) (l : Lt s) (β α : s.V → b.Λ) : Bd s → ℝ :=
  half (route (l.X D) (delta b β α))

theorem current_rev (b : SBas D) (l : Lt s) (β α : s.V → b.Λ) :
    current b l α β = -current b l β α := by
  have h : delta b α β = -(delta b β α) := funext fun x => (neg_sub _ _).symm
  rw [current, current, h, route_neg]
  ext e
  simp [half, neg_div]

theorem current_diag (b : SBas D) (l : Lt s) (α : s.V → b.Λ) :
    current b l α α = 0 := by
  have h : delta b α α = 0 := funext fun _ => sub_self _
  rw [current, h, route_zero]
  ext e
  simp [half]

theorem current_congr {l' : Lt s} (hX : l.X D = l'.X D) :
    current b l β α = current b l' β α := by rw [current, current, hX]

theorem current_of_FW (h : FW (l.X D) l.deg (delta b β α)) :
    (∀ e, current b l β α e ≠ 0 → bfs e ∈ l.X D ∧ bsn e ∈ l.X D) ∧
    (∑ e, |current b l β α e|) ≤ (l.deg : ℝ) / 2 ∧
    ∀ x, divJ (current b l β α) x = b.q (β x) - b.q (α x) := by
  have hf := route_spec h
  refine ⟨fun e he => hf.inside e (fun hz => he (by simp [current, half, hz])), ?_, fun x => ?_⟩
  · rw [current, half_cost]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hf.cost) (by norm_num)
  · rw [current, divJ_half, hf.balance]
    unfold delta SBas.q
    push_cast
    ring

end FH.C86F

#print axioms FH.C86F.cert_iff
#print axioms FH.C86F.Cert.zero
#print axioms FH.C86F.Cert.neg
#print axioms FH.C86F.route_zero
#print axioms FH.C86F.route_neg
#print axioms FH.C86F.route_spec
#print axioms FH.C86F.divJ_row
#print axioms FH.C86F.divJ_half
#print axioms FH.C86F.half_cost
#print axioms FH.C86F.current_rev
#print axioms FH.C86F.current_diag
#print axioms FH.C86F.current_congr
#print axioms FH.C86F.current_of_FW

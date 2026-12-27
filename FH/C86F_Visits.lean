/-
Marked events in the actual expansion. At g = a = 0 the pin coefficient
and the skew-only coefficient vanish. In particular source-free balance is
applicable to every nonzero rescaled entry, including failed visits.
-/
import FH.C86F_Exchange
import FH.R6_Re

open Matrix FH.HI FH.P FH.PA
noncomputable section
namespace FH.C86F

variable {D : Local} {s : FHG.Shape} {b : SBas D} {l : Lt s}
  {β α : s.V → b.Λ} {ε : ℝ} {hor : Bool}

/-- Field-free rescaled weight on any shape. -/
def weight₀ (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s) :=
  (if l.src = 0 ∧ l.skew = false then (D.τ : ℂ) else 0) • sit b s (l.mat D ε hor)

theorem weight₀_ne (hD : D.Good) :
    weight₀ b ε hor l β α ≠ 0 ↔
      l.src = 0 ∧ l.skew = false ∧ sit b s (l.mat D ε hor) β α ≠ 0 := by
  rw [weight₀, Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
  have hτ : (D.τ : ℂ) ≠ 0 := by exact_mod_cast hD.τpos.ne'
  by_cases h : l.src = 0 ∧ l.skew = false
  · simp [h.1, h.2, hτ]
  · rw [if_neg h]
    tauto

theorem marked_real (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s)
    (β α : s.V → b.Λ) : (sit b s (l.mat D ε hor) β α).im = 0 :=
  Complex.conj_eq_iff_im.mp (R6.sit_re b (R6.mat_r hD ε hor l) β α)

theorem weight₀_real (hD : D.Good) (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt s)
    (β α : s.V → b.Λ) : (weight₀ b ε hor l β α).im = 0 := by
  rw [weight₀, Matrix.smul_apply, smul_eq_mul]
  split <;> simp [Complex.mul_im, marked_real hD]

theorem weight₀_row (hD : D.Good) (hn : weight₀ b ε hor l β α ≠ 0) (g : s.V → ℝ) :
    ∑ x, g x * (b.q (β x) - b.q (α x)) =
      ∑ e, (g (bsn e) - g (bfs e)) * current b l β α e := by
  obtain ⟨hs, -, hm⟩ := (weight₀_ne hD).mp hn
  exact current_row hD hs hm g

theorem failed_visit (hD : D.Good) (hd : l.deg ≤ 2) (hn : weight₀ b ε hor l β α ≠ 0) :
    (∃ x ∈ l.X D, b.succ (α x) = false) ∧ (∃ x ∈ l.X D, b.succ (β x) = false) ∧
    (∑ e, |current b l β α e|) ≤ (l.deg : ℝ) / 2 ∧
    ∀ x, divJ (current b l β α) x = b.q (β x) - b.q (α x) := by
  obtain ⟨hs, -, hm⟩ := (weight₀_ne hD).mp hn
  obtain ⟨hi, ho⟩ := PC.sand_of b s hD ε hor l hd hm
  exact ⟨hi, ho, current_half_mass hD hs hm, current_div hD hs hm⟩

section torus
variable {L : ℕ} {l : Lt (FHG.tor L)} {β α : Sl L → b.Λ}

theorem Mfy_zero (b : SBas D) (ε : ℝ) (hor : Bool) (l : Lt (FHG.tor L)) :
    PD.Mfy b ε hor L FHG.Fld.zero 0 l = weight₀ b ε hor l := by
  have h0 : FH.W.cx FHG.Fld.zero 0 = 0 := by change ((0:ℝ):ℂ) = 0; simp
  have h1 : FH.W.cx FHG.Fld.zero 1 = 0 := by change ((0:ℝ):ℂ) = 0; simp
  have h3 : FH.W.cx FHG.Fld.zero 3 = 0 := by change ((0:ℝ):ℂ) = 0; simp
  unfold PD.Mfy weight₀ Lt.fy
  cases hk : l.skew <;> by_cases hs : l.src = 0 <;> simp [h0, h1, h3, hs]

/-- Nonzero actual marked entry, with the τ, pin and field factors included. -/
theorem Mfy_balance [NeZero L] (hD : D.Good) (h2 : 2 ≤ L)
    (hn : PD.Mfy b ε hor L FHG.Fld.zero 0 l β α ≠ 0) :
    l.src = 0 ∧ l.skew = false ∧
    (∀ x, x ∉ l.X D → β x = α x) ∧
    (∑ e, |linkCurrent h2 b l β α e|) ≤ (l.deg : ℝ) / 2 ∧
    ∀ g : HI.Site L → ℝ,
      ∑ x, g x * (b.q (β (FH.HX.vE L x)) - b.q (α (FH.HX.vE L x))) =
        ∑ e : Link L, (g e.snd - g e.fst) * linkCurrent h2 b l β α e := by
  have hoff := PD.h00 hD b ε hor L FHG.Fld.zero 0 l β α hn
  rw [Mfy_zero] at hn
  obtain ⟨hs, hk, hm⟩ := (weight₀_ne hD).mp hn
  exact ⟨hs, hk, hoff, link_mass h2 hD hs hm, link_row h2 hD hs hm⟩

/-- No hidden parallel edge on a torus of side at least four. -/
theorem only_bond (h4 : 4 ≤ L) {e f : Bd (FHG.tor L)}
    (hi : bfs f ∈ Xe _ e) (ho : bsn f ∈ Xe _ e) : f = e := by
  have hne := PB.tor_ne h4 f
  apply PB.tor_ext h4
  simp only [Xe, Finset.mem_insert, Finset.mem_singleton] at hi ho
  unfold Xe
  rcases hi with hi | hi <;> rcases ho with ho | ho
  · exact (hne (hi.trans ho.symm)).elim
  · rw [hi, ho]
  · rw [hi, ho, Finset.pair_comm]
  · exact (hne (hi.trans ho.symm)).elim

/-- On a single edge the marked choice is exactly the same signed pulse
as for ordinary exchange, with the actual (possibly half-integral) mass. -/
theorem edge_current (h4 : 4 ≤ L) (hD : D.Good) {e : Bd (FHG.tor L)}
    (hx : l.X D = Xe _ e) (hl : l.src = 0) (hn : sit b (FHG.tor L) (l.mat D ε hor) β α ≠ 0) :
    current b l β α = ordinaryCurrent b e β α := by
  have off (f : Bd (FHG.tor L)) (hf : f ≠ e) : current b l β α f = 0 := by
    by_contra hz
    have h := current_support hD hl hn f hz
    rw [hx] at h
    exact hf (only_bond h4 h.1 h.2)
  have hu : current b l β α = pulse e (current b l β α e) := by
    funext f
    by_cases hf : f = e
    · simp [hf, pulse]
    · simp [off f hf, pulse, hf]
  have he := current_div hD hl hn (bsn e)
  rw [hu, pulse_div, if_pos rfl, if_neg (PB.tor_ne h4 e), sub_zero] at he
  rw [hu, he]; rfl

end torus
end FH.C86F

#print axioms FH.C86F.weight₀_ne
#print axioms FH.C86F.marked_real
#print axioms FH.C86F.weight₀_real
#print axioms FH.C86F.weight₀_row
#print axioms FH.C86F.failed_visit
#print axioms FH.C86F.Mfy_zero
#print axioms FH.C86F.Mfy_balance
#print axioms FH.C86F.only_bond
#print axioms FH.C86F.edge_current

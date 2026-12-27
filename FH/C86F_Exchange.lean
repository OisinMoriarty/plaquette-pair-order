/-
H.4. The ordinary, successful event is the actual projected PC.Bnd.
The current is one signed unit of pair charge, regardless of the c/s
channel. A crossed-field coefficient instead has absolute value two.
-/
import FH.C86F_Torus
import FH.PD_Cmp
import FH.Sanity

open Matrix FH.HI FH.P FH.PA
noncomputable section
namespace FH.C86F
variable {D : Local} {s : FHG.Shape} {b : SBas D} {e : Bd s}
  {β α : s.V → b.Λ}

/-- The successful part of a single physical bond in exchange-time units. -/
def ordinary (b : SBas D) (e : Bd s) :=
  sit b s (PP D s (Xe s e) * PC.Bnd s D FHG.Fld.zero e * PP D s (Xe s e))

structure Exchange (b : SBas D) (e : Bd s) (β α : s.V → b.Λ) : Prop where
  out_ok : ∀ x ∈ Xe s e, b.succ (β x) = true
  in_ok : ∀ x ∈ Xe s e, b.succ (α x) = true
  off : ∀ z, z ∉ Xe s e → β z = α z
  step : ordMove (b.prox (α (bfs e))) (b.prox (α (bsn e)))
    (b.prox (β (bfs e))) (b.prox (β (bsn e))) = true

lemma Exchange.reverse (h : Exchange b e β α) : Exchange b e α β :=
  ⟨h.in_ok, h.out_ok, fun x hx => (h.off x hx).symm,
    (ordMove_symm _ _ _ _).trans h.step⟩

open Classical in
theorem ordinary_eval (hD : D.Good) (ne : bfs e ≠ bsn e) (β α : s.V → b.Λ) :
    ordinary b e β α = if Exchange b e β α then (1/2 : ℂ) else 0 := by
  rw [ordinary, PC.bond_entry b s hD _ e ne]
  have ht : tiltB s FHG.Fld.zero e = 0 := by simp [tiltB, FHG.Fld.zero]
  have hk : PC.skB s FHG.Fld.zero e = 0 := by simp [PC.skB, FHG.Fld.zero]
  rw [ht, hk, mvW]
  split
  next h =>
    split
    next hm =>
      rw [if_pos (Exchange.mk h.1.1 h.1.2 h.2 hm)]
      simp
    next hm =>
      rw [if_neg (fun he => hm he.step), Complex.ofReal_zero]
  next h =>
    rw [if_neg (fun he => h ⟨⟨he.out_ok,he.in_ok⟩, he.off⟩)]

theorem ordinary_iff (hD : D.Good) (ne : bfs e ≠ bsn e) :
    ordinary b e β α ≠ 0 ↔ Exchange b e β α := by
  classical
  rw [ordinary_eval hD ne]
  split
  · simp_all
  · simp_all

theorem ordinary_real_symm (hD : D.Good) (ne : bfs e ≠ bsn e) (β α : s.V → b.Λ) :
    (ordinary b e β α).im = 0 ∧ ordinary b e β α = ordinary b e α β := by
  classical
  rw [ordinary_eval hD ne, ordinary_eval hD ne]
  by_cases h : Exchange b e β α
  · rw [if_pos h, if_pos h.reverse]; norm_num
  · rw [if_neg h, if_neg fun k => h k.reverse]; simp

/-- A unit transfer on the given bond, with arbitrary signed amplitude. -/
def pulse (e : Bd s) (m : ℝ) (f : Bd s) : ℝ := if f = e then m else 0

theorem pulse_sum (e : Bd s) (m : ℝ) (w : Bd s → ℝ) :
    ∑ f, w f * pulse e m f = w e * m := by simp [pulse, mul_ite]

theorem pulse_mass (e : Bd s) (m : ℝ) : ∑ f, |pulse e m f| = |m| := by
  rw [Finset.sum_eq_single e]
  · simp [pulse]
  · intro f _ hf; simp [pulse, hf]
  · intro h; exact (h (Finset.mem_univ _)).elim

theorem pulse_div (e : Bd s) (m : ℝ) (x : s.V) :
    divJ (pulse e m) x = (if bsn e = x then m else 0) - if bfs e = x then m else 0 := by
  have h (p : Bd s → Prop) [DecidablePred p] :
      (∑ f, if p f then pulse e m f else 0) = if p e then m else 0 := by
    rw [Finset.sum_eq_single e]
    · simp [pulse]
    · intro f _ hf; simp [pulse, hf]
    · intro hn; exact (hn (Finset.mem_univ _)).elim
  rw [divJ, h, h]

theorem q_success (hD : D.Good) {i : b.Λ} (h : b.succ i = true) :
    b.q i = ((b.prox i).n : ℝ) := by
  exact (congrArg b.q (PD.lab_prox b h)).symm.trans (PD.q_lab b hD _)

/-- No arbitrary choice is needed for these currents, even on a two-site
period where an unordered pair can have two bond labels. -/
def ordinaryCurrent (b : SBas D) (e : Bd s) (β α : s.V → b.Λ) : Bd s → ℝ :=
  pulse e (b.q (β (bsn e)) - b.q (α (bsn e)))

theorem ordinary_rev (b : SBas D) (e : Bd s) (β α : s.V → b.Λ) :
    ordinaryCurrent b e α β = -ordinaryCurrent b e β α := by
  funext f
  simp only [ordinaryCurrent, pulse, Pi.neg_apply]
  split <;> simp

theorem ordinary_support (f : Bd s) (hf : ordinaryCurrent b e β α f ≠ 0) :
    f = e ∧ bfs f ∈ Xe s e ∧ bsn f ∈ Xe s e := by
  have he : f = e := by by_contra h; exact hf (if_neg h)
  simp [he, Xe]

theorem Exchange.charge (h : Exchange b e β α) (hD : D.Good) :
    b.q (β (bfs e)) - b.q (α (bfs e)) = -(b.q (β (bsn e)) - b.q (α (bsn e))) ∧
    |b.q (β (bsn e)) - b.q (α (bsn e))| = 1 := by
  have hf : bfs e ∈ Xe s e := by simp [Xe]
  have ht : bsn e ∈ Xe s e := by simp [Xe]
  rw [q_success hD (h.out_ok _ hf), q_success hD (h.in_ok _ hf),
      q_success hD (h.out_ok _ ht), q_success hD (h.in_ok _ ht)]
  have hc := ordMove_conserves _ _ _ _ h.step
  have sum := hc.1
  have h₁ : (b.prox (β (bfs e))).n - (b.prox (α (bfs e))).n =
      -((b.prox (β (bsn e))).n - (b.prox (α (bsn e))).n) := by omega
  have h₂ : |(b.prox (β (bsn e))).n - (b.prox (α (bsn e))).n| = 1 := by
    rw [abs_eq (by decide : (0 : ℤ) ≤ 1)]
    rcases hc.2.2 with h | h <;> omega
  exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂⟩

theorem ordinary_mass (hD : D.Good) (ne : bfs e ≠ bsn e)
    (hn : ordinary b e β α ≠ 0) :
    ∑ f, |ordinaryCurrent b e β α f| = 1 := by
  rw [ordinaryCurrent, pulse_mass]
  exact (((ordinary_iff hD ne).mp hn).charge hD).2

theorem ordinary_div (hD : D.Good) (ne : bfs e ≠ bsn e) (hn : ordinary b e β α ≠ 0)
    (x : s.V) : divJ (ordinaryCurrent b e β α) x = b.q (β x) - b.q (α x) := by
  have h := (ordinary_iff hD ne).mp hn
  rw [ordinaryCurrent, pulse_div]
  by_cases h1 : bfs e = x
  · subst x
    rw [if_neg ne.symm, if_pos rfl, zero_sub, (h.charge hD).1]
  by_cases h2 : bsn e = x
  · subst x; rw [if_pos rfl, if_neg ne, sub_zero]
  rw [if_neg h2, if_neg h1, h.off x (by simp [Xe, Ne.symm h1, Ne.symm h2]), sub_self, sub_self]

theorem ordinary_row (hD : D.Good) (ne : bfs e ≠ bsn e)
    (hn : ordinary b e β α ≠ 0) (g : s.V → ℝ) :
    ∑ x, g x * (b.q (β x) - b.q (α x)) =
      ∑ f, (g (bsn f) - g (bfs f)) * ordinaryCurrent b e β α f := by
  rw [← divJ_row]
  exact Finset.sum_congr rfl fun x _ => by rw [ordinary_div hD ne hn x]

theorem ordinary_link_row {L : ℕ} [NeZero L] (h4 : 4 ≤ L) {e : Bd (FHG.tor L)}
    {β α : (FHG.tor L).V → b.Λ} (hD : D.Good) (hn : ordinary b e β α ≠ 0)
    (g : HI.Site L → ℝ) :
    ∑ x, g x * (b.q (β (FH.HX.vE L x)) - b.q (α (FH.HX.vE L x))) =
      ∑ u : Link L, (g u.snd - g u.fst) * ordinaryCurrent b e β α (lkB L (by omega) u) :=
  link_transport (by omega) (fun x => b.q (β x) - b.q (α x)) _
    (ordinary_row hD (PB.tor_ne h4 e) hn) g

end FH.C86F

#print axioms FH.C86F.Exchange.reverse
#print axioms FH.C86F.ordinary_eval
#print axioms FH.C86F.ordinary_iff
#print axioms FH.C86F.ordinary_real_symm
#print axioms FH.C86F.pulse_sum
#print axioms FH.C86F.pulse_mass
#print axioms FH.C86F.pulse_div
#print axioms FH.C86F.q_success
#print axioms FH.C86F.ordinary_rev
#print axioms FH.C86F.ordinary_support
#print axioms FH.C86F.Exchange.charge
#print axioms FH.C86F.ordinary_mass
#print axioms FH.C86F.ordinary_div
#print axioms FH.C86F.ordinary_row
#print axioms FH.C86F.ordinary_link_row

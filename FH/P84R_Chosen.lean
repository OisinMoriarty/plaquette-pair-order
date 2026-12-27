/-
One representative for each selected time slot, on its original lift.
This supplies the extra component of every marked cube estimate.
-/
import FH.P84R_Marked
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
open FHG (Fix3 Par Model prm Pref)
variable {P : Params} {L J ℓ b j : ℕ} {ρ δ s c : ℝ} {R : List FHG.Flag}
    {M : Model} {F : Fix3} {q : Par} {μ m Cp : ℝ} {V : Network L J → Prop}

namespace Pick
variable (p : Pick P L J ℓ ρ R)

def board (δ : ℝ) (j : ℕ) : Board L ℓ :=
  ⟨p.grid.side_pos,by
    have h : 2*(ℓ:ℝ) ≤ L := by linarith [p.grid.high]
    exact_mod_cast h,
    (p.A.1,p.A.2.1),start p.A δ L j⟩

theorem corner (δ : ℝ) (j : ℕ) :
    (p.board δ j).piece corners = p.grid.first p.A δ j :=
  (p.board δ j).corner_box

def rep (h : j ∈ p.indices) : Fin R.length := Classical.choose (Finset.mem_image.mp h)

theorem rep_spec (h : j ∈ p.indices) :
    p.rep h ∈ p.group ∧ timeslot L R (p.rep h) = j :=
  Classical.choose_spec (Finset.mem_image.mp h)

def event (j : ℕ) := if h : j ∈ p.indices then some (R.get (p.rep h)) else none

theorem event_some {e : FHG.Flag} (h : p.event j = some e) :
    ∃ i ∈ p.group, timeslot L R i = j ∧ R.get i = e := by
  unfold event at h
  split at h
  next m => exact ⟨p.rep m,(p.rep_spec m).1,(p.rep_spec m).2,Option.some.inj h⟩
  contradiction

theorem bonus_event (s c : ℝ) (j : ℕ) :
    bonus P s c (p.event j) =
      if j ∈ p.indices then c*s^(3-2*P.γ) else 0 := by
  unfold event bonus
  split <;> simp_all

theorem extra (l : 256*(P.K:ℝ) ≤ ρ) (d : 0 < δ) (u : δ < 1)
    (j : ℕ) (e : FHG.Flag) (h : p.event j = some e) :
    e.rho = 0 ∧ 256 ≤ e.r ∧ Chosen P ℓ ((p.board δ j).piece corners) e := by
  obtain ⟨i,hg,rfl,rfl⟩ := p.event_some h
  have m := List.get_mem R i
  have t := p.tests.test _ m
  have r := (p.tests.radius _ m).2
  have a : 0 < (P.K:ℝ) := by linarith [p.grid.big]
  rw [p.corner]
  refine ⟨?_,?_,p.depth i hg δ d u⟩
  · rw [t];rfl
  apply le_of_mul_le_mul_left _ a
  linarith
end Pick

theorem Prepared.rates (h : Prepared M F q μ m c Cp b L J) (d : 2*b₀ ∣ b)
    (φ : FHGR.U.PotOkM q.ε₀ (Pref M F q μ L)) :
    Rates (concrete M F q μ m b L J V) (FHGR.ellOf b L) F.X.C₂ c (2*M.cμ) := by
  have f := h.localF
  have p : b₀ ∣ b := dvd_trans (dvd_mul_left _ _) d
  exact ⟨(h.scales V).rank,φ,f.charge,(by norm_num : (256:ℝ) ≤ 1024).trans f.large,
    f.K₀,dvd_mul_of_dvd_left p _,h.localP V,f.stand⟩

theorem Prepared.retained_low (h : Prepared M F q μ m c Cp b L J) :
    256*(F.X.P₀.K:ℝ) ≤ radius b L F.X.P₀.K := by
  have y := (max_le_iff.mp (max_le_iff.mp h.room.room).2).2
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (show 256 ≤ Real.sqrt L by linarith) (Nat.cast_nonneg _)).trans
    (h.room.bounds h.localF.ok).1

#print axioms Pick.extra
#print axioms Pick.bonus_event
#print axioms Prepared.rates
#print axioms Prepared.retained_low
end FH.P84R

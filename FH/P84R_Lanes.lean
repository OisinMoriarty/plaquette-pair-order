/-
Only flags with the full reserved ball in the assigned cube receive a
premium in that cube. Selected retained tests are inserted independently.
-/
import FH.P84R_Distribute
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.P84R
open FH Classical
variable {P : Params} {L J ℓ j : ℕ} {ρ δ : ℝ} {w : World} {i : Index}
    {e : FHG.Flag} {R Fl : List FHG.Flag}

namespace Pick
variable (p : Pick P L J ℓ ρ R)

def slot (δ : ℝ) (e : FHG.Flag) := slotTime L p.A δ e.x
def idx (δ : ℝ) (e : FHG.Flag) := address L ℓ p.A δ e.x
def fits (δ : ℝ) (e : FHG.Flag) :=
  ((p.board δ (p.slot δ e)).piece (p.idx δ e)).gdeep e.x (16*e.r)
def included (δ : ℝ) (e : FHG.Flag) : Bool := decide (p.fits δ e)
def keep (δ : ℝ) (Fl : List FHG.Flag) := Fl.filter (p.included δ)
def lost (δ : ℝ) (Fl : List FHG.Flag) := Fl.filter fun e => !(p.included δ e)
def row (δ : ℝ) (Fl : List FHG.Flag) := bin (p.slot δ) (p.keep δ Fl)
def lanes (δ : ℝ) (Fl : List FHG.Flag) (j : ℕ) := bin (p.idx δ) (p.row δ Fl j)
def bundle (δ : ℝ) (Fl : List FHG.Flag) (j : ℕ) :=
  family L ℓ (p.event j) (p.lanes δ Fl j)

theorem mem_keep : e ∈ p.keep δ Fl ↔ e ∈ Fl ∧ p.fits δ e := by
  simp [keep,included]

theorem mem_lost : e ∈ p.lost δ Fl ↔ e ∈ Fl ∧ ¬p.fits δ e := by
  simp [lost,included]

theorem mem_lane : e ∈ p.lanes δ Fl j i ↔
    e ∈ Fl ∧ p.fits δ e ∧ p.slot δ e = j ∧ p.idx δ e = i := by
  simp only [lanes,row,bin_mem,mem_keep,and_assoc]

theorem mem_bundle : e ∈ p.bundle δ Fl j ↔ p.event j = some e ∨ e ∈ p.row δ Fl j := by
  simp only [bundle,family,flatten,List.mem_flatMap,Finset.mem_toList]
  constructor
  · rintro ⟨i,_,h⟩
    unfold enrich at h
    split at h
    · rcases List.mem_append.mp h with a|a
      · exact Or.inl (Option.mem_toList.mp a)
      exact Or.inr (bin_mem.mp a).1
    exact Or.inr (bin_mem.mp h).1
  rintro (m|m)
  · exact ⟨corners,solid_subset _ _ corner_mem,by simp [enrich,m]⟩
  refine ⟨p.idx δ e,solid_subset _ _ (address_mem ..),?_⟩
  have h : e ∈ p.lanes δ Fl j (p.idx δ e) := bin_mem.mpr ⟨m,rfl⟩
  unfold enrich
  split
  · exact List.mem_append_right _ h
  exact h

theorem empty_lane (h : i ∉ solid) : p.lanes δ Fl j i = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e m
  obtain ⟨_,_,_,rfl⟩ := p.mem_lane.mp m
  exact h (address_mem ..)

theorem price_split (δ : ℝ) (Fl : List FHG.Flag) :
    premium Fl = premium (p.keep δ Fl) + premium (p.lost δ Fl) := by
  induction Fl with
  | nil => simp [premium,keep,lost]
  | cons e Fl ih =>
    cases h : p.included δ e <;>
      simp [premium,keep,lost,h] at * <;> linarith

end Pick

namespace Situated
variable {p : Pick w.P w.L w.J ℓ w.ρ R} (a : Situated w p δ Fl)

include a in
theorem lane (s : Scales w) (j : ℕ) (i : Index) :
    FHG.FlagsOk w.P w.r₀ ℓ ((p.board δ j).piece i) (p.lanes δ Fl j i) := by
  constructor
  · intro e h
    have z := a.scale e (p.mem_lane.mp h).1
    refine ⟨z.1,(le_div_iff₀ (by linarith [p.grid.big] : 0 < (w.P.K:ℝ))).mpr ?_⟩
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left z.2 (Nat.cast_nonneg _)).trans
      (s.rhi.trans (by linarith [p.grid.wide,p.grid.long]))
  · intro e h
    obtain ⟨_,f,rfl,rfl⟩ := p.mem_lane.mp h
    exact f
  · exact List.Pairwise.filter _ (List.Pairwise.filter _ (List.Pairwise.filter _ a.disj))
  · intro e h
    rw [a.coef _ (p.mem_lane.mp h).1]
    exact ⟨zero_le_one,le_add_of_nonneg_right (by positivity)⟩
  exact fun e h => a.law e (p.mem_lane.mp h).1

include a in
theorem families (s : Scales w) (l : 256*(w.P.K:ℝ) ≤ w.ρ)
    (d : 0 < δ) (u : δ < 1) (j : ℕ) :
    (p.board δ j).Families w (p.lanes δ Fl j) (p.event j) :=
  ⟨fun _ _ h => p.empty_lane h,fun i _ => a.lane s j i,p.extra l d u j⟩

#print axioms Pick.mem_bundle
#print axioms Pick.empty_lane
#print axioms Pick.price_split
#print axioms lane
#print axioms families
end Situated
end FH.P84R

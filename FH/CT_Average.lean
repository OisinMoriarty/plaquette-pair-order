import FH.CT_Band
open Matrix MeasureTheory
open scoped Kronecker ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.CT
open FH.HI FH.HR FH.P FH.PA
variable {S T : Type} [Fintype S] [DecidableEq S] [Fintype T] [DecidableEq T]
    {D : Local} {d e J K : ℕ} [NeZero d] [NeZero e] [NeZero J] [NeZero K]
open FH.PB FH.R6
variable {L : ℕ}
namespace Axis
variable {A : Axis d L} {B : Axis e L}


def avg {ι : Type} (s : Finset ι) (f : ι → ℝ) := (∑ i ∈ s, f i) / s.card

variable {ι ν : Type} {s : Finset ι} {f : ι → ℝ}

lemma pos_card (hs : s.Nonempty) : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.2 hs

lemma band_avg (hs : s.Nonempty) (h : ∀ i ∈ s, A.Band (f i)) : A.Band (avg s f) := by
  unfold Band avg
  rw [le_div_iff₀ (pos_card hs),div_le_iff₀ (pos_card hs)]
  constructor
  · simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (s:=s)
      (f:=fun _ => (A.o:ℝ)) (g:=f) fun i hi => (h i hi).1
  · simpa only [Finset.sum_const,nsmul_eq_mul,mul_comm] using Finset.sum_le_sum (s:=s)
      (f:=f) (g:=fun _ => (A.o:ℝ)+L+1) fun i hi => (h i hi).2

lemma center (hs : s.Nonempty) (h : ∀ i ∈ s, A.Band (f i)) {p : ℝ} (hp : A.Band p) :
    p + (∑ i ∈ s, cdf d (f i - p)) / s.card = avg s f := by
  have s₀ : (s.card:ℝ) ≠ 0 := (pos_card hs).ne'
  rw [Finset.sum_congr rfl (fun i hi => diff (h i hi).broad hp),Finset.sum_sub_distrib,
    Finset.sum_const,nsmul_eq_mul,avg]
  field_simp
  ring

lemma avg_shift [DecidableEq ν] {u : ι → ν} {g : ν → ℝ} {k : ℝ}
    (hs : s.Nonempty) (hu : Set.InjOn u s) (h : ∀ i ∈ s, g (u i) = f i + k) :
    avg (s.image u) g = avg s f + k := by
  have s₀ : (s.card:ℝ) ≠ 0 := (pos_card hs).ne'
  rw [avg,avg,Finset.sum_image hu, Finset.card_image_of_injOn hu,Finset.sum_congr rfl h,
    Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
  field_simp

end Axis
#print axioms Axis.center
#print axioms Axis.avg_shift
end FH.CT

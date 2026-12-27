/-
The primitive vertical charge is the negative time-weighted sum of the observed proxy changes.
-/
import FH.CY_TClock
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CY
open FH.C Classical
open FH.HI FH.PA FH.PB FH.R6 FH.P
open FHG (tor)
variable {D₀ : Local} {b : SBas D₀} {v : Fin 3 → ℝ} {d J : ℕ} [NeZero d] [NeZero J]
  {V : CbB d J} {P : Params} {Q : Box} {hor : Bool} {ε κ δ t : ℝ}
  {x : Pl d} {y : Site} {o : Bool} {e : ExB d J}
  {G A : Finset (MkB d J)} {ω : Hs d} {h : HB d J}

open FH.AR
variable {u : (Ysy b ε hor d).Ω} {Z : Finset (Sl d × Fin J)}
  {j : Fin J} {k : Fin u.1.1} {χ : Bool}

theorem failed_charge (hD : D₀.Good) (l : Q.len < J) (p : Enters Q Z)
    (f : cfg b ε hor d J Z u) (w : Entries b ε hor d u) (s : ℝ) :
    ∑ x, (stt u s x).elim 0 (fun i => b.q i) = ∑ x, held u (Nt u.2 s) x := by
  have e : ∀ x, (stt u s x).elim 0 (fun i => b.q i) = held u (Nt u.2 s) x -
      (stt u s x).elim 0 (fun i => (FH.PH.spL b i : ℝ)) / 2 := by
    intro x
    change _ = (Dfl b (stt u s x):ℝ) - _
    cases stt u s x
    · simp [Dfl]
    simp only [Dfl,Option.elim_some,SBas.q,FH.PH.spL]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun x _ => e x,Finset.sum_sub_distrib,←Finset.sum_div]
  have k := no_spin hD l p f w s
  unfold FH.PH.spS' at k
  exact sub_eq_self.mpr (div_eq_zero_iff.mpr (.inl k))

theorem held_clock (hD : D₀.Good) (l : Q.len < J) (p : Enters Q Z)
    (f : cfg b ε hor d J Z u) (w : Entries b ε hor d u) (h : quiet u)
    (s : ℝ) (h0 : 0 ≤ s) (h1 : s < J) :
    ∑ x, held u (Nt u.2 s) x = -∑ i, tick Q J (u.2 i) s * total u i := by
  have z : ∀ r : ℝ, 0 ≤ r → r < J → ¬inT Q J r → ∑ x, held u (Nt u.2 r) x = 0 := by
    intro r r0 r1 e
    refine Finset.sum_eq_zero fun x _ => ?_
    change (Dfl b (stt u r x):ℝ) = 0
    rw [idle p f r0 r1 e x]
    simp [Dfl]
  by_cases c : inT Q J s
  · have t := md_pos (J:=J) Q.t0
    have e := z _ t.1 t.2 (base_out l)
    simp only [tick,if_pos c,add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [←Finset.mul_sum,zero_total hD f.1 w h,mul_zero,add_zero,
      partial_total hD f.1 w h f.2.1.2,partial_total hD f.1 w h f.2.1.2,e]
    ring
  simp [tick,c,z s h0 h1 c]

theorem vertical (hD : D₀.Good) (l : Q.len < J) (p : Enters Q Z)
    (f : cfg b ε hor d J Z u) (w : Entries b ε hor d u) (h : quiet u) :
    qin b ε hor d J u = -∑ i, spanT Q J (u.2 i) * total u i := by
  rw [←tick_integral,←intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_before J] with s ns
  rw [Set.uIoc_of_le (Nat.cast_nonneg J)]
  intro hs
  exact (failed_charge hD l p f w s).trans
    (held_clock hD l p f w h s hs.1.le (lt_of_le_of_ne hs.2 ns))

#print axioms vertical
end FH.CY

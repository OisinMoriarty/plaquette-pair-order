import FH.P84T_Reassemble
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH Classical FH.HX.Cu FH.QG.SH.MF FH.RiskH.Translate
open FH.P84A (TemplateT)
attribute [local irreducible] FHG.cps
variable {d J : ℕ} {V Q : Box} {G H A : FHG.Graph} {L ℓ I : List Ev} {i j : PA.KT d}
  {N K : List Timed} {P : Params} {B : ℝ≥0∞} {z : TemplateT d J V G L j}

theorem path_lift (d J G i ℓ) :
    (path d J G i ℓ).lift = FHG.liftH d J (FHG.perW i) (P84A.base G ℓ) := by
  have a := P84A.rec_lift d J G i (pack ℓ).2.1 (pack ℓ).2.2
  rw [show lst (pack ℓ).2.1 (pack ℓ).2.2 = ℓ from unroll_pack ℓ] at a
  exact a

theorem path_halves (d J G i ℓ Q) :
    FHG.halves Q (path d J G i ℓ).liftFl = P84A.halvesT d J Q ℓ := by
  have a := P84A.rec_halves d J G i (pack ℓ).2.1 (pack ℓ).2.2 Q
  rw [show lst (pack ℓ).2.1 (pack ℓ).2.2 = ℓ from unroll_pack ℓ] at a
  exact a

theorem path_occ (b : P84A.Based d J G) (i ℓ) :
    (path d J G i ℓ).occ = P84A.occupied d J (P84A.base G ℓ) i := by
  have a := P84A.rec_occ b i (pack ℓ).2.1 (pack ℓ).2.2
  rw [show lst (pack ℓ).2.1 (pack ℓ).2.2 = ℓ from unroll_pack ℓ] at a
  exact a

theorem same_admission {l m : Record} (lo : ∀ x ∈ Q.sites, m.wlo x = l.wlo x)
    (hi : ∀ x ∈ Q.sites, m.whi x = l.whi x) (a : m.acts.Perm l.acts) :
    Admitted P B Q m ↔ Admitted P B Q l := by
  have e : Related Q 0 0 l m :=
    ⟨fun x h => by simpa using lo x h,fun x h => by simpa using hi x h,by
      rw [show move 0 0 = id from funext move_zero,List.map_id]
      exact a⟩
  simpa only [zero_shift] using (admission (P:=P) (H:=B) e)

theorem wall_test (h : P84A.LocalCut d J V actual G A H K) (m : P84A.MixT d J V L I ℓ)
    (s : z.Seen (P84A.base G ℓ) i N) :
    Admitted P B V (P84R.recordAt (path d J G i ℓ) actual A V) ↔
      Admitted P B V (z.wall actual A) := by
  refine same_admission ?_ ?_ ?_
  · intro x a
    simp only [P84R.recordAt,path_lift]
    exact (s.faces h a).1
  · intro x a
    simp only [P84R.recordAt,path_lift]
    exact (s.faces h a).2
  simp only [P84R.recordAt,path_halves]
  exact (m.blind (P84A.blind_at_cut h.place)).append_right _

namespace Arena
variable {c : Arena} {x : V3} {u : ℝ} {e : Option FHG.Flag}

theorem priced_admitted {i : PA.KT c.d} (n : c.density (c.priced e x u Q) i ℓ ≠ 0) :
    Admitted c.P c.H Q (P84R.recordAt (path c.d c.J c.G i ℓ) actual (c.localGraph x u) Q) := by
  have a := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp
      (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp n).2).2).2).2
  unfold check P84R.gate at a
  split at a
  · assumption
  exact False.elim (a rfl)

theorem Opened.admitted (p : Opened c x u Q) {j : PA.KT c.d}
    (w : TemplateT c.d c.J Q c.G L j) (n : c.density (c.priced e x u Q) w.original w.whole ≠ 0) :
    Admitted c.P c.H Q (w.wall actual (c.localGraph x u)) :=
  (wall_test p.local_cut w.mix (w.forward p.local_cut w.mix w.generic w.valid).2).mp
    (priced_admitted n)

#print axioms path_lift
#print axioms path_halves
#print axioms path_occ
#print axioms same_admission
#print axioms wall_test
#print axioms priced_admitted
#print axioms Opened.admitted
end Arena
end P84T

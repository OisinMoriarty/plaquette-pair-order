import FH.P84T_Shuffle
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T.Wrap
open FH FH.P84A FH.HX.Cu FH.HX.Sh FH.QG.SH.MF Classical
variable {d J n k : ℕ} {V : Box} {X Y W Z : Pay}
    {s : Fin k → ℝ} {e : Fin k → FreeEvent} {t : Fin n → ℝ} {f : Fin n → FreeEvent}
    {S : Set ℝ} {I L ℓ : List Ev}

def Supported (V : Box) (Z : Pay) :=
  ∀ n (t : Fin n → ℝ) (f : Fin n → FreeEvent), t ∈ Sx V.t0 V.t1 n →
    Z (lst t f) ≠ 0 → ∀ y ∈ ms t f, inP V y.1 y.2

structure Compare (d J : ℕ) (V : Box) (S : Set ℝ) (X Y : Pay) (L : List Ev)
    (W Z : Pay) : Prop where
  bill : mass V W ≤ mass V Z
  support : Supported V Z
  compare : ∀ I ℓ, MixT d J V L I ℓ → Clean J S ℓ → X ℓ ≤ W I ∧ Z I ≤ Y ℓ

def Relay (d J : ℕ) (V : Box) (S : Set ℝ) (X Y : Pay) :=
  ∀ L, Outer d J V S L → ∃ W Z, Compare d J V S X Y L W Z

theorem null (h : ∀ I ℓ, MixT d J V L I ℓ → Clean J S ℓ → X ℓ = 0) :
    Compare d J V S X Y L (fun _ => 0) (fun _ => 0) :=
  ⟨le_rfl,fun _ _ _ _ a => False.elim (a rfl),fun I ℓ m q =>
    ⟨(h I ℓ m q).le,zero_le _⟩⟩

theorem relay_at (p : Place d J V) (r : Relay d J V S X Y) (b : S.Countable)
    (mx : Borel X) (my : Borel Y)
    (hs : s ∈ Sx 0 J k) (a : ∀ i, s i ∉ S) (m : ∀ i, out d J V (s i) (e i)) :
    FH.HX.Sh.J 0 J (tor d J V (batch s e X)) ≤ FH.HX.Sh.J 0 J (tor d J V (batch s e Y)) := by
  have o := outer_ok p hs a m
  obtain ⟨W,Z,t⟩ := r (lst s e) o
  rw [rotate p (batch_mm mx s e),rotate p (batch_mm my s e)]
  refine le_trans ?_ (t.bill.trans ?_)
  · refine J_le (barred_countable J b s) fun n v f hv h => ?_
    by_cases g : ∀ y ∈ ms v f, inP V y.1 y.2
    · obtain ⟨ℓ,w,l,q⟩ := route p o hs.1 hv h g
      rw [q,up_eq _ _ hv.1]
      exact (t.compare _ _ w l).1
    rw [box,ind_f g,zero_mul]
    exact zero_le _
  refine J_le (barred_countable J b s) fun n v f hv h => ?_
  rw [up_eq _ _ hv.1]
  change Z (lst v f) ≤ _
  by_cases y : Z (lst v f) = 0
  · exact y.trans_le (zero_le _)
  obtain ⟨ℓ,w,l,q⟩ := route p o hs.1 hv h (t.support n v f hv y)
  rw [q]
  exact (t.compare _ _ w l).2

theorem transfer (p : Place d J V) (r : Relay d J V S X Y) (b : S.Countable)
    (mx : Borel X) (my : Borel Y) :
    mass (FHG.tbox d J) X ≤ mass (FHG.tbox d J) Y := by
  have a (f : FreeEvent) : MeasurableSet {t | out d J V t f} := (marked_meas _ _ _ f).compl
  have k : (FHG.tbox d J).t1 = J := by simp [Box.t1,FHG.tbox,p.hJ]
  rw [mass,mass,k,shuffleT (up_meas (assign X) mx) _ _ a,shuffleT (up_meas (assign Y) my) _ _ a]
  refine ENNReal.tsum_le_tsum fun n => ENNReal.tsum_le_tsum fun e => ?_
  refine lintegral_mono_ae ((ae_restrict_iff' (Sx_meas _ _ n)).mpr
    ((ne_ae' b).mono fun s m hs => ?_))
  by_cases c : ∀ i,out d J V (s i) (e i)
  · exact mul_le_mul' le_rfl (relay_at p r b mx my hs m c)
  rw [ind_f c,zero_mul,zero_mul]

#print axioms null
#print axioms relay_at
#print axioms transfer
end P84T.Wrap

/-
The torus energy splits into the energy of the cut box and an exterior
reference. Only supports through the shell are charged. The exterior keeps
its torus weights, so periodic images are neither lost nor counted twice.
-/
import FH.P84T_Reroot
import FH.RF_Local
noncomputable section
namespace P84T
open FH FHG FH.HX.Cu FH.DT FH.BR Classical
open FH.R4 hiding Srt
open FH.P84A
variable {d J : ℕ} {V : Box} {B : FHG.Graph} {T : List Timed} {i : PA.KT d}
  {X S : Finset Cell} {U Y : History} {M N : FHG.Marks} {Φ : FHG.MPot} {ε : ℝ}

def Away (d J : ℕ) (V : Box) (X : Finset Cell) :=
  ∀ z ∈ X, ¬ cm V z ∧ winS d z.1 ∧ ∀ t ∈ cellTime z.2, covered J t ∧
    ∀ a b k : ℤ, ¬ FH.RiskF.inside V (z.1.1+a*d,z.1.2+b*d) (t+k*J)

theorem Away.remote (p : FH.P84A.Place d J V) (a : Away d J V X) {z : Cell} (hz : z ∈ X) {t : ℝ}
    (ht : t ∈ cellTime z.2) : P84A.remote d J V z.1 t :=
  remote_of_shifts p ((a z hz).2.2 t ht).2

/-- weight of a support that misses the open cut -/
def shareOut (d J : ℕ) (V : Box) (X : Finset Cell) : ℝ :=
  if ∀ z ∈ X, ¬ cm V z then kap d J (regionT d J V) X else 0

def refT (Φ : FHG.MPot) (d J : ℕ) (V : Box) (U : History) (M : FHG.Marks) : ℝ :=
  ∑' X, shareOut d J V X * Φ X U M

structure Matches (d J : ℕ) (V : Box) (S : Finset Cell) (W : History) (K : FHG.Marks)
    (Y : History) (N : FHG.Marks) (U : History) (M : FHG.Marks) : Prop where
  iw : ∀ X, Str V X → AgreeOn X W Y
  ow : ∀ X, Away d J V X → AgreeOn X W U
  im : ∀ X, Str V X → (∀ z ∈ X, z ∉ S) → MarksSame X K N
  om : ∀ X, Away d J V X → (∀ z ∈ X, z ∉ S) → MarksSame X K M

theorem away_of (q : Centered d J V) (k : kap d J (regionT d J V) X ≠ 0)
    (m : ∀ z ∈ X, ¬ cm V z) : Away d J V X := fun z hz =>
  ⟨m z hz,(q.exposed k _ hz).1,fun _ ht =>
    ⟨(q.exposed k _ hz).time ht,fun _ _ _ h => by
      obtain ⟨x,f,r⟩ := q.unique (near_of_kap k hz) ht h
      exact m z hz ⟨x,f.trans ht.2,ht.1.trans_lt r⟩⟩⟩

theorem share_kap (h : shareOut d J V X ≠ 0) : kap d J (regionT d J V) X ≠ 0 := by
  unfold shareOut at h
  split_ifs at h with a
  · exact h
  · exact absurd rfl h

theorem shareOut_le (d J : ℕ) (V : Box) (X : Finset Cell) : |shareOut d J V X| ≤ 1 := by
  unfold shareOut
  split_ifs
  · exact kap_le _ _ _ _
  · simp

theorem quiet (P : Soft ε Φ) (loose : Loose Φ) (q : Centered d J V)
    {W : History} {K : FHG.Marks} (bd : bdC V ⊆ S) (f : Matches d J V S W K Y N U M)
    (a : ∀ z ∈ X, z ∉ S) :
    kap d J (regionT d J V) X * Φ X W K - (if V.inside X then Φ X Y N else 0) -
      shareOut d J V X * Φ X U M = 0 := by
  rcases X.eq_empty_or_nonempty with rfl|hx
  · simp [P.empty]
  by_cases co : FH.B.Conn X
  swap
  · simp [P.conn X co]
  by_cases m : ∃ z ∈ X, cm V z
  · obtain ⟨z,hz,k⟩ := m
    have b : ∀ z ∈ X, z ∉ bdC V := fun z hz u => a z hz (bd u)
    have r := cm_str (cm_all co b hz k) b
    rw [q.unit r.inside hx,if_pos r.inside,shareOut,if_neg (fun h => h z hz k),
      loose.reads X W Y K N (f.iw X r) (f.im X r a)]
    ring
  push_neg at m
  have ni : ¬ V.inside X := by
    obtain ⟨z,hz⟩ := hx
    exact fun i => m _ hz (ins_cm i hz)
  rw [if_neg ni,sub_zero,shareOut,if_pos m]
  by_cases k : kap d J (regionT d J V) X = 0
  · rw [k,zero_mul,zero_mul,sub_self]
  have o := away_of q k m
  rw [loose.reads X W U K M (f.ow X o) (f.om X o a),sub_self]

theorem torus_fee (P : Soft ε Φ) (loose : Loose Φ) (hd : Even d)
    (q : Centered d J V) (g : Regular d J T) (b : Based d J B)
    (c : run (primary d T) (perW i) = some (perW i)) (bd : bdC V ⊆ S)
    (f : Matches d J V S (liftH d J (perW i) T) (liftM d J B.marks) Y N U M) :
    |PhiT Φ d J (perW i) T B.marks - FHG.PhiOnM Φ V .open_ N Y - refT Φ d J V U M| ≤ 3*S.card := by
  rw [reroot P loose hd q g b c]
  obtain ⟨β,b₁,b₂⟩ := P.norm
  have b₀ (X) := (abs_nonneg _).trans (b₁ X U M)
  obtain ⟨s,t⟩ := FH.HX.Sh.supp_sum b₀ b₂ S
  let W := liftH d J (perW i) T
  let K := liftM d J B.marks
  let x := fun X => kap d J (regionT d J V) X * Φ X W K
  let y := fun X => if V.inside X then Φ X Y N else 0
  let z := fun X => shareOut d J V X * Φ X U M
  have sx : Summable x := terms_ok P d J _ W K
  have sy : Summable y := by
    have e : y = fun X => (if V.inside X then (1:ℝ) else 0) * Φ X Y N :=
      funext fun X => by unfold y; split_ifs <;> simp
    rw [e]
    refine Soft.sum_ok P (regionT d J V) Y N _ (fun X => by split_ifs <;> simp)
      fun X hx h => ?_
    obtain ⟨r,hr⟩ := hx
    have h : V.inside X := by by_contra k; exact h (if_neg k)
    exact ⟨r,q.contained h hr,hr⟩
  have sz : Summable z := Soft.sum_ok P (regionT d J V) U M _ (shareOut_le d J V)
    fun _ _ h => (kap_mem (share_kap h)).2
  have small {a v r : ℝ} (h : |a| ≤ 1) (k : |v| ≤ r) : |a*v| ≤ r := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h).trans k
  have u : ∀ X, |x X-y X-z X| ≤ 3 * (if ∃ z ∈ S, z ∈ X then β X else 0) := by
    intro X
    by_cases a : ∃ z ∈ S, z ∈ X
    · rw [if_pos a]
      have i := small (kap_le d J (regionT d J V) X) (b₁ X W K)
      have o := small (shareOut_le d J V X) (b₁ X U M)
      have j : |y X| ≤ β X := by
        change |if V.inside X then Φ X Y N else 0| ≤ _
        split
        · exact b₁ X _ _
        · rw [abs_zero]; exact b₀ _
      exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add i j)) o).trans
        (by linarith))
    · rw [if_neg a,mul_zero]
      exact le_of_eq (by
        rw [abs_eq_zero]
        exact quiet P loose q bd f fun z hz h => a ⟨z,h,hz⟩)
  have v := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) u (s.mul_left 3)
  change |(∑' X, x X)-(∑' X, y X)-(∑' X, z X)| ≤ _
  rw [← sx.tsum_sub sy,← (sx.sub sy).tsum_sub sz]
  have r : |∑' X,(x X-y X-z X)| ≤ ∑' X, |x X-y X-z X| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (f:=fun X => x X-y X-z X) (by
      simpa only [Real.norm_eq_abs] using v)
  refine r.trans ((v.tsum_le_tsum u (s.mul_left 3)).trans ?_)
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (t.trans (mul_le_of_le_one_right (Nat.cast_nonneg _) P.small))
    (by norm_num)

#print axioms quiet
#print axioms torus_fee
end P84T

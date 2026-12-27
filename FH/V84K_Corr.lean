/-
V84K_Corr. Term 0 of H.13 (AA R R') at one history.
* `uu`       the coefficient u{0,2} of one function for two bins; `uu_sum` all bins cost F a;
* `i4_zero`  the joining term as (squares of the slopes + sum of uu) times two rows;
* `aw`       the weight of `Item0`: uu times the rows at times moved into the unit cells of the bins;
* `zero_split` at J | m: bin sum of the events + sum over functions of `aa (aw)` + an error `er`;
* `er_lim`   the error tends to zero at almost every history (K9.osc), `er_le` it is bounded.
-/
import FH.V84K_Bare

open MeasureTheory Filter Topology FH.C
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.V84KB
open Classical Function FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.W13.Slot FH.C86Z FH.C86F FH.C86Q FH.C86Q.TT FH.V84S FH.K9
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)
open FH.V84K (LDom Tz events DenLoc)
open FH.Q84.Need (cutO cutV)
open FH.W13.Phys (nE)
open FH.K8 (dc dc_mem mul_avB)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ} {E : Type} [Fintype E]

theorem blk_two {α : Type} [Fintype α] (p : Fin 4 → α → ℂ) (X : Jet α) :
    V84Z.blk p X {0,2} = ∑ a, p 0 a * ∑ c, p 2 c * X ![some a,none,some c,none] := by
  unfold V84Z.blk
  rw [show (List.finRange 4).filter (· ∈ ({0,2} : Finset (Fin 4))) = [0,2] by decide]
  change C86Z.probe (p 0) 0 (C86Z.probe (p 2) 2 X) vacant = _
  unfold C86Z.probe
  rw [if_pos (show (vacant : Slot α) 0 = none from rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [if_pos (by simp [vacant])]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  congr 2
  funext i; fin_cases i <;> simp [update, vacant]

def s02 {M : ℕ} (a : Link d → E) (k l : Fin M) (e e' : Link d) : Slot (C86Z.Coord Bool (Pl d) (Fin M × E)) :=
  ![some (.inr (k,a e)),none,some (.inr (l,a e')),none]

variable (b ε P hor c R₀ N) in
def uu (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) (m : ℕ) (s s' : Bool) (k l : Fin (m^2))
    (α : Lab' b ε P hor d J c R₀ N) (e e' : Link d) (γ : HB d J) : ℂ :=
  (Interface.potN b ε P hor d J c R₀ (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l)) (cutO d ρ (bin J (m^2)))
    (cutV b ε hor d τ (bin J (m^2))) N).val α.1 γ ∅ (s02 a k l e e')

variable {ρ : ℝ → Ac d → E → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E → ℂ} {a : Link d → E}

/-- all bins at once -/
theorem uu_sum {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m)
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8)
    (s s' : Bool) (α : Lab' b ε P hor d J c R₀ N) (e e' : Link d) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    ∑ k, ∑ l, ‖uu b ε P hor c R₀ N ρ τ a m s s' k l α e e' γ‖ ≤ F α.1 := by
  haveI : Nonempty (Fin (m^2)) := ⟨⟨0,by positivity⟩⟩
  let K := Fin (m^2) × Fin (m^2)
  let R : Readout J (K × Bool) := Readout.sample (fun q => u4 J m s s' q.1.1 q.1.2 q.2) fun q => u4_mem J m s s' q.1.1 q.1.2 q.2
  have hL : FH.W13.L.Phys.LProbes b ε hor d J R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8 :=
    ⟨by norm_num,fun u => hp _ (u4_mem J m s s' u.1 u.2)⟩
  have key := h8.1 R _ _ hL α.1 γ hγ ∅
  set A := (Interface.potN b ε P hor d J c R₀ R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) N).val α.1 γ ∅ with hA
  let df : K := Classical.arbitrary _
  let bn : Pat (Fin (m^2) × E) → K := fun p => match p 0, p 2 with
    | some (some z), some (some z') => (z.1,z'.1)
    | _, _ => df
  have ex := FH.W13.extract (K := K) A id (fun u v => v = s02 a u.1 u.2 e e') bn (by
    rintro u v rfl; rfl)
  refine le_trans (le_of_eq ?_) (ex.trans key)
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]
  have hs : FH.V84R.Sub (b := b) (ε := ε) (hor := hor) (d := d) (Readout.sample (u4 J m s s' k l) (u4_mem J m s s' k l))
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) R (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2)))
      (fun t => ((k,l),t)) id := ⟨fun _ _ => rfl,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
  have r := FH.V84R.re_pot (P := P) (c := c) (R₀ := R₀) hs N α.1 γ ∅ (s02 a k l e e')
  refine congrArg norm (r.symm.trans ?_)
  change A _ = A _
  congr 1
  funext i
  fin_cases i <;> rfl

section one
variable {q : Couplings b ε hor d}

theorem uu_zero (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a)
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N)
    {m : ℕ} (hm : 0 < m) (hd : J ∣ m) {s s' : Bool} {k l : Fin (m^2)} (α : Lab' b ε P hor d J c R₀ N)
    {i j : Link d × Fin J} (hi : dc J (lft J (m^2) k) = i.2) (hj : dc J (lft J (m^2) l) = j.2) {γ : HB d J} (hγ : γ ∈ Tz d J)
    (h : ¬ (i ∈ J86S.legs (book F hF) α ∧ j ∈ J86S.legs (book F hF) α)) :
    uu b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 γ = 0 := by
  obtain ⟨i,ki⟩ := i
  obtain ⟨j,kj⟩ := j
  dsimp only at hi hj
  have M0 : 0 < m^2 := by positivity
  have dM : J ∣ m^2 := dvd_pow hd two_ne_zero
  by_contra hne
  refine h ⟨(J86S.mem_legs _).2 (FH.V84K.cl_units ?_),(J86S.mem_legs _).2 (FH.V84K.cl_units ?_)⟩
  · by_contra hc
    rw [← hi] at hc
    exact hne (hev _ _ _ _ _ _ (FH.K8.near_cut ao av hq M0 dM k i) α.1 hc γ hγ ∅ _ ⟨0,rfl⟩)
  · by_contra hc
    rw [← hj] at hc
    exact hne (hev _ _ _ _ _ _ (FH.K8.near_cut ao av hq M0 dM l j) α.1 hc γ hγ ∅ _ ⟨2,rfl⟩)

/-- slope of an event in the slot of a bin -/
theorem sl_bin (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ)) {M : ℕ} (k : Fin M) (e : Link d) (γ : HB d J) (i : Fin γ.1.1.1) :
    V84Z.sl (ptest (d := d) k (a e)) (V84Z.slope d J (cutO d ρ (bin J M)) γ i) =
      if γ.1.2 i ∈ bin J M k then Complex.I * (q.u (γ.1.1.2.2 i) e : ℂ) else 0 := by
  unfold V84Z.sl
  have : ∑ z, ptest (d := d) k (a e) (.inr z) * V84Z.slope d J (cutO d ρ (bin J M)) γ i z = V84Z.slope d J (cutO d ρ (bin J M)) γ i (k,a e) := by
    simp [ptest]
  rw [this]
  unfold V84Z.slope
  generalize γ.1.1.2.2 i = x
  cases x with
  | inl x =>
    change (if _ then _ else _) = _
    split_ifs
    · exact ao _ _ _
    · rfl
  | inr x =>
    have z : q.u (.inr x) e = 0 := by
      have := q.u_le (.inr x) e
      change _ ≤ 2 * (0:ℝ) at this
      rw [mul_zero] at this; exact abs_nonpos_iff.1 this
    rw [z]; simp

/-- **the joining term 0** -/
theorem i4_zero [Fintype (Lab' b ε P hor d J c R₀ N)] (hD : D.Good) (h₂ : 2 ≤ d)
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ)) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (s s' : Bool)
    (e e' : Link d) (k l : Fin (m^2)) (γ : HB d J) :
    I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 0 γ =
      (∑ i, (if γ.1.2 i ∈ bin J (m^2) k then (q.u (γ.1.1.2.2 i) e : ℂ) else 0) * (if γ.1.2 i ∈ bin J (m^2) l then (q.u (γ.1.1.2.2 i) e' : ℂ) else 0) +
        ∑ α : Lab' b ε P hor d J c R₀ N, uu b ε P hor c R₀ N ρ τ a m s s' k l α e e' γ) *
      rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ := by
  have um := u4_mem J m s s' k l
  have r1 := read_Vc (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) hD h₂ (ρ := cutO d ρ (bin J (m^2))) (τ := cutV b ε hor d τ (bin J (m^2)))
    um false (f e) 1 (p4 (d := d) (f e) (f e') (a e) (a e') k l) rfl γ
  have r3 := read_Vc (b := b) (ε := ε) (P := P) (hor := hor) (c := c) (R₀ := R₀) (N := N) hD h₂ (ρ := cutO d ρ (bin J (m^2))) (τ := cutV b ε hor d τ (bin J (m^2)))
    um true (f e') 3 (p4 (d := d) (f e) (f e') (a e) (a e') k l) rfl γ
  change (-∑ i, V84Z.sl (ptest k (a e)) _ * V84Z.sl (ptest l (a e')) _ + V84Z.blk _ _ {0,2}) * (V84Z.rd _ _ + V84Z.blk _ _ {1} + -(o e:ℂ)) *
    (V84Z.rd _ _ + V84Z.blk _ _ {3} + -(o e':ℂ)) = _
  rw [r1, r3]
  congr 1
  congr 1
  congr 1
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sl_bin (q := q) ao, sl_bin (q := q) ao]
    split_ifs
    · linear_combination (-(q.u (γ.1.1.2.2 i) e : ℂ) * (q.u (γ.1.1.2.2 i) e' : ℂ)) * Complex.I_mul_I
    all_goals simp
  · rw [blk_two]
    change ∑ z, ptest k (a e) z * ∑ z2, ptest l (a e') z2 * _ = _
    rw [ptest_sum, ptest_sum, FH.K9.on_lab]
    rfl

/-- a time inside the circle lies in one unit cell -/
theorem cel_one {t : ℝ} (ht : 0 < t ∧ t < J) (x : ℂ) : ∑ j : Fin J, (if t ∈ cel j then x else 0) = x := by
  have h0 : 0 < ⌈t⌉₊ := Nat.ceil_pos.2 ht.1
  have h1 : ⌈t⌉₊ ≤ J := Nat.ceil_le.2 ht.2.le
  have e (n : ℕ) (hn : (n:ℝ) < t ∧ t ≤ n + 1) : ⌈t⌉₊ = n + 1 := (Nat.ceil_eq_iff (by omega)).2 ⟨by simpa using hn.1, by simpa using hn.2⟩
  rw [Finset.sum_eq_single ⟨⌈t⌉₊ - 1, by omega⟩]
  · rw [if_pos]
    have g := (Nat.ceil_eq_iff (n := ⌈t⌉₊) (by omega)).1 rfl
    have g2 : (((⌈t⌉₊ - 1 : ℕ) : ℝ)) + 1 = ⌈t⌉₊ := by exact_mod_cast Nat.sub_add_cancel h0
    exact ⟨g.1, by change t ≤ ((⌈t⌉₊ - 1 : ℕ) : ℝ) + 1; rw [g2]; exact g.2⟩
  · intro j _ hj
    rw [if_neg]
    intro hh
    exact hj (Fin.ext (by have := e j hh; change (j:ℕ) = ⌈t⌉₊ - 1; omega))
  · simp

/-- the two actions of one event are on the same bond -/
theorem u_diag (x : Ac d) {e e' : Link d} (h : e ≠ e') : q.u x e * q.u x e' = 0 := by
  by_contra hne
  have n1 : 0 < onLink e x := lt_of_le_of_ne (onLink_nn _ _) fun h0 => hne (by
    have := q.u_le x e; rw [← h0, mul_zero] at this; rw [abs_nonpos_iff.1 this, zero_mul])
  have n2 : 0 < onLink e' x := lt_of_le_of_ne (onLink_nn _ _) fun h0 => hne (by
    have := q.u_le x e'; rw [← h0, mul_zero] at this; rw [abs_nonpos_iff.1 this, mul_zero])
  unfold onLink at n1 n2
  split at n1
  · split_ifs at n1 with a1
    · dsimp only at n2
      split_ifs at n2 with a2
      · exact h (a1.trans a2.symm)
      · exact lt_irrefl _ n2
    · exact lt_irrefl _ n1
  · exact lt_irrefl _ n1

/-- **the bare part of term 0 is the sum of `bz`** -/
theorem bare_bz (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {m : ℕ} (hm : 0 < m) (γ : HB d J) :
    (avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2),
      (∑ i, (if γ.1.2 i ∈ bin J (m^2) k then (q.u (γ.1.1.2.2 i) e : ℂ) else 0) * (if γ.1.2 i ∈ bin J (m^2) l then (q.u (γ.1.1.2.2 i) e' : ℂ) else 0)) *
      rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ) =
    ∑ z : Link d × Fin J, bz b ε P hor c R₀ N (fun x => q.u x z.1 ^ 2) f o m 1 1 z γ := by
  have M0 := pow_pos hm 2
  have L (s s' : Bool) : (∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2),
      (∑ i, (if γ.1.2 i ∈ bin J (m^2) k then (q.u (γ.1.1.2.2 i) e : ℂ) else 0) * (if γ.1.2 i ∈ bin J (m^2) l then (q.u (γ.1.1.2.2 i) e' : ℂ) else 0)) *
      rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ) =
      ∑ e, ∑ i, ((q.u (γ.1.1.2.2 i) e ^ 2 : ℝ) : ℂ) * (rr b ε P hor c R₀ N f o m 1 e s (ix J (m^2) (γ.1.2 i)) γ * rr b ε P hor c R₀ N f o m 1 e s' (ix J (m^2) (γ.1.2 i)) γ) := by
    refine Finset.sum_congr rfl fun e _ => ?_
    have s1 (e' : Link d) : (∑ k : Fin (m^2), ∑ l : Fin (m^2),
        (∑ i, (if γ.1.2 i ∈ bin J (m^2) k then (q.u (γ.1.1.2.2 i) e : ℂ) else 0) * (if γ.1.2 i ∈ bin J (m^2) l then (q.u (γ.1.1.2.2 i) e' : ℂ) else 0)) *
        rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ) =
        ∑ i, ((q.u (γ.1.1.2.2 i) e * q.u (γ.1.1.2.2 i) e' : ℝ) : ℂ) * (rr b ε P hor c R₀ N f o m 1 e s (ix J (m^2) (γ.1.2 i)) γ * rr b ε P hor c R₀ N f o m 1 e' s' (ix J (m^2) (γ.1.2 i)) γ) := by
      have t (i : Fin γ.1.1.1) : ((q.u (γ.1.1.2.2 i) e * q.u (γ.1.1.2.2 i) e' : ℝ) : ℂ) * (rr b ε P hor c R₀ N f o m 1 e s (ix J (m^2) (γ.1.2 i)) γ * rr b ε P hor c R₀ N f o m 1 e' s' (ix J (m^2) (γ.1.2 i)) γ) =
          ∑ k : Fin (m^2), ∑ l : Fin (m^2), (if γ.1.2 i ∈ bin J (m^2) k then (q.u (γ.1.1.2.2 i) e : ℂ) else 0) * (if γ.1.2 i ∈ bin J (m^2) l then (q.u (γ.1.1.2.2 i) e' : ℂ) else 0) *
            rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ := by
        have a1 := bin_one (J := J) M0 (γ.2.tm i) fun k => (q.u (γ.1.1.2.2 i) e : ℂ) * rr b ε P hor c R₀ N f o m 1 e s k γ
        have a2 := bin_one (J := J) M0 (γ.2.tm i) fun k => (q.u (γ.1.1.2.2 i) e' : ℂ) * rr b ε P hor c R₀ N f o m 1 e' s' k γ
        have : ((q.u (γ.1.1.2.2 i) e * q.u (γ.1.1.2.2 i) e' : ℝ) : ℂ) * (rr b ε P hor c R₀ N f o m 1 e s (ix J (m^2) (γ.1.2 i)) γ * rr b ε P hor c R₀ N f o m 1 e' s' (ix J (m^2) (γ.1.2 i)) γ) =
          ((q.u (γ.1.1.2.2 i) e : ℂ) * rr b ε P hor c R₀ N f o m 1 e s (ix J (m^2) (γ.1.2 i)) γ) * ((q.u (γ.1.1.2.2 i) e' : ℂ) * rr b ε P hor c R₀ N f o m 1 e' s' (ix J (m^2) (γ.1.2 i)) γ) := by
          push_cast; ring
        rw [this, ← a1, ← a2, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        split_ifs <;> ring
      simp only [t, Finset.sum_mul]
      refine Eq.trans ?_ (Finset.sum_comm (s := (Finset.univ : Finset (Fin (m^2)))) (t := (Finset.univ : Finset (Fin γ.1.1.1))))
      refine Finset.sum_congr rfl fun k _ => ?_
      exact Finset.sum_comm
    simp only [s1]
    rw [Finset.sum_eq_single e]
    · simp only [pow_two]
    · intro e' _ he
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [u_diag _ (Ne.symm he)]; simp
    · simp
  simp only [L]
  rw [Fintype.sum_prod_type]
  refine (avB_sum _ _).trans ?_
  refine Finset.sum_congr rfl fun e _ => ?_
  refine (avB_sum _ _).trans ?_
  simp only [bz_eq _ f o hm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cel_one (γ.2.tm i), mul_avB]
end one

/-! ### rows moved into the cells -/
theorem dc_ucell {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (k : Fin (m^2)) : ((dc J (lft J (m^2) k) : Fin J) : ℕ) = ucell J m k := by
  have hJ := Nat.pos_of_ne_zero (NeZero.ne J)
  obtain ⟨a, a'⟩ := FH.K9.bin_cell hJ hm hd k
  have l := ucell_lt hJ hm hd k.isLt
  have p : (0:ℝ) < (J:ℝ)/(m^2:ℕ) := by have : (0:ℝ) < J := by exact_mod_cast hJ
                                       positivity
  have f : ⌊lft J (m^2) k⌋₊ = ucell J m k := (Nat.floor_eq_iff ((Nat.cast_nonneg _).trans a)).2 ⟨a, by linarith⟩
  change min ⌊lft J (m^2) k⌋₊ (J-1) = _
  rw [f]; omega

variable (b ε P hor c R₀ N) in
/-- the row at the time moved into the closed cell of the bin -/
def rc (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (e : Link d) (s : Bool) (k : Fin (m^2)) (γ : HB d J) : ℂ :=
  Vt b ε P hor J c R₀ N (f e) (ctime (dc J (lft J (m^2) k) : Fin J) (rawk J m 1 s k)) γ - o e

theorem ct_mem (n : Fin J) (w : ℝ) : 0 ≤ ctime n w ∧ ctime n w ≤ J := by
  have h := ctime_mem n w
  have k0 : (0:ℝ) ≤ (n:ℕ) := Nat.cast_nonneg _
  have kJ : ((n:ℕ):ℝ) + 1 ≤ J := by exact_mod_cast n.isLt
  exact ⟨k0.trans h.1, h.2.trans kJ⟩

variable (b ε P hor c R₀ N) in
/-- **the weights of Item0** -/
def aw (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ)
    (α : Lab' b ε P hor d J c R₀ N) (γ : HB d J) (i j : Link d × Fin J) : ℂ :=
  avB fun s s' => ∑ k : Fin (m^2), ∑ l : Fin (m^2), if dc J (lft J (m^2) k) = i.2 ∧ dc J (lft J (m^2) l) = j.2 then
    uu b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 γ * (rc b ε P hor c R₀ N f o m i.1 s k γ * rc b ε P hor c R₀ N f o m j.1 s' l γ) else 0

theorem group2 {A X : Type} [Fintype A] [Fintype X] (g : A → A → ℂ) (p q : X) :
    ∑ i : A × X, ∑ j : A × X, (if p = i.2 ∧ q = j.2 then g i.1 j.1 else 0) = ∑ a, ∑ a', g a a' := by
  simp only [Fintype.sum_prod_type, ite_and]
  simp [Finset.sum_ite_eq, Finset.sum_ite_irrel]

theorem shuf4 {A K : Type} [Fintype A] [Fintype K] (g : K → K → A → A → ℂ) :
    ∑ k, ∑ l, ∑ i, ∑ j, g k l i j = ∑ i, ∑ j, ∑ k, ∑ l, g k l i j := by
  have h := Fintype.sum_equiv (⟨fun p => (p.2.2.1,p.2.2.2,p.1,p.2.1), fun p => (p.2.2.1,p.2.2.2,p.1,p.2.1),
    fun _ => rfl,fun _ => rfl⟩ : K × K × A × A ≃ A × A × K × K) (fun p => g p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => g p.2.2.1 p.2.2.2 p.1 p.2.1) fun _ => rfl
  simpa only [Fintype.sum_prod_type] using h

section sums
variable {q : Couplings b ε hor d}
theorem aa_sum (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a)
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N)
    {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (α : Lab' b ε P hor d J c R₀ N) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    J86S.aa (book F hF) α (aw b ε P hor c R₀ N ρ τ a f o m α γ) =
      avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), uu b ε P hor c R₀ N ρ τ a m s s' k l α e e' γ *
        (rc b ε P hor c R₀ N f o m e s k γ * rc b ε P hor c R₀ N f o m e' s' l γ) := by
  have z (i j) (h : ¬ (i ∈ J86S.legs (book F hF) α ∧ j ∈ J86S.legs (book F hF) α)) : aw b ε P hor c R₀ N ρ τ a f o m α γ i j = 0 := by
    unfold aw avB
    rw [Finset.sum_eq_zero, zero_div]
    intro s _
    refine Finset.sum_eq_zero fun s' _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun l _ => ?_
    split_ifs with hf
    · rw [uu_zero F hF ao av hq hev hm hd α hf.1 hf.2 hγ h, zero_mul]
    · rfl
  have full : J86S.aa (book F hF) α (aw b ε P hor c R₀ N ρ τ a f o m α γ) = ∑ i : Link d × Fin J, ∑ j : Link d × Fin J, aw b ε P hor c R₀ N ρ τ a f o m α γ i j := by
    unfold J86S.aa
    refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_).trans (Finset.sum_congr rfl fun i _ =>
      Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_)
    · exact Finset.sum_eq_zero fun j _ => z i j fun h => hi h.1
    · exact z i j fun h => hj h.2
  rw [full]
  have e1 (s s' : Bool) : ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), uu b ε P hor c R₀ N ρ τ a m s s' k l α e e' γ *
        (rc b ε P hor c R₀ N f o m e s k γ * rc b ε P hor c R₀ N f o m e' s' l γ) =
      ∑ i : Link d × Fin J, ∑ j : Link d × Fin J, ∑ k : Fin (m^2), ∑ l : Fin (m^2), if dc J (lft J (m^2) k) = i.2 ∧ dc J (lft J (m^2) l) = j.2 then
        uu b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 γ * (rc b ε P hor c R₀ N f o m i.1 s k γ * rc b ε P hor c R₀ N f o m j.1 s' l γ) else 0 := by
    let G : Fin (m^2) → Fin (m^2) → Link d → Link d → ℂ := fun k l e e' => uu b ε P hor c R₀ N ρ τ a m s s' k l α e e' γ *
        (rc b ε P hor c R₀ N f o m e s k γ * rc b ε P hor c R₀ N f o m e' s' l γ)
    let G' : Fin (m^2) → Fin (m^2) → Link d × Fin J → Link d × Fin J → ℂ := fun k l i j => if dc J (lft J (m^2) k) = i.2 ∧ dc J (lft J (m^2) l) = j.2 then
        uu b ε P hor c R₀ N ρ τ a m s s' k l α i.1 j.1 γ * (rc b ε P hor c R₀ N f o m i.1 s k γ * rc b ε P hor c R₀ N f o m j.1 s' l γ) else 0
    refine (shuf4 G).symm.trans (Eq.trans ?_ (shuf4 G'))
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    refine (group2 (A := Link d) (X := Fin J) (G k l) (dc J (lft J (m^2) k)) (dc J (lft J (m^2) l))).symm.trans
      (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    by_cases hh : dc J (lft J (m^2) k) = i.2 ∧ dc J (lft J (m^2) l) = j.2
    · exact (if_pos hh).trans (if_pos hh).symm
    · exact (if_neg hh).trans (if_neg hh).symm
  simp only [e1, aw, avB_sum]

variable (b ε P hor c R₀ N) in
/-- the error of moving the rows -/
def er [Fintype (Lab' b ε P hor d J c R₀ N)] (ρ : ℝ → Ac d → E → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E → ℂ) (a : Link d → E) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) (m : ℕ) (γ : HB d J) : ℂ :=
  avB fun s s' => ∑ e, ∑ e', ∑ α : Lab' b ε P hor d J c R₀ N, ∑ k : Fin (m^2), ∑ l : Fin (m^2), uu b ε P hor c R₀ N ρ τ a m s s' k l α e e' γ *
    (rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ - rc b ε P hor c R₀ N f o m e s k γ * rc b ε P hor c R₀ N f o m e' s' l γ)

/-- **term 0 at one history** -/
theorem zero_split [Fintype (Lab' b ε P hor d J c R₀ N)] (hD : D.Good) (h₂ : 2 ≤ d) (F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ) (hF : ∀ a, 0 ≤ F a)
    (ao : ∀ s x e, ρ s (.inl x) (a e) = Complex.I * (q.u (.inl x) e : ℂ))
    (av : ∀ s v e, τ s v (a e) = C86Z.Physical.factor b ε hor d 0 v * (Complex.I * (q.w v e : ℂ)))
    (hq : FH.W13.Repairs.LocalC q) (hev : FH.K9.EvLoc b ε P hor d J c R₀ N)
    {m : ℕ} (hm : 0 < m) (hd : J ∣ m) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {γ : HB d J} (hγ : γ ∈ Tz d J) :
    (avB fun s s' => ∑ e, ∑ e', ∑ k : Fin (m^2), ∑ l : Fin (m^2), I4 b ε P hor (J := J) c R₀ ρ τ N f o a m s s' e e' k l 0 γ) =
      ∑ z : Link d × Fin J, bz b ε P hor c R₀ N (fun x => q.u x z.1 ^ 2) f o m 1 1 z γ +
      ∑ α : Lab' b ε P hor d J c R₀ N, J86S.aa (book F hF) α (aw b ε P hor c R₀ N ρ τ a f o m α γ) + er b ε P hor c R₀ N ρ τ a f o m γ := by
  have av2 (g h : Bool → Bool → ℂ) : avB (fun s s' => g s s' + h s s') = avB g + avB h := by
    unfold avB; simp only [Fintype.sum_bool]; ring
  simp only [aa_sum F hF ao av hq hev hm hd f o _ hγ]
  rw [← bare_bz f o hm γ, ← avB_sum, er, ← av2, ← av2]
  congr 1
  funext s s'
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Lab' b ε P hor d J c R₀ N)))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Lab' b ε P hor d J c R₀ N)))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e' _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Lab' b ε P hor d J c R₀ N))), Finset.sum_comm (s := (Finset.univ : Finset (Lab' b ε P hor d J c R₀ N)))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Lab' b ε P hor d J c R₀ N))), Finset.sum_comm (s := (Finset.univ : Finset (Lab' b ε P hor d J c R₀ N)))]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [i4_zero (q := q) hD h₂ ao, add_mul, add_mul, add_assoc]
  congr 1
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem er_bd [Fintype (Lab' b ε P hor d J c R₀ N)] {F : (Interface.scalN b ε P hor d J c R₀ N).ι → ℝ} (hF : ∀ a, 0 ≤ F a) (h8 : LDom b ε P hor d J c R₀ N 8 F) {m : ℕ} (hm : 0 < m)
    (hp : ∀ (u : Bool → ℝ) (hu : ∀ t, 0 ≤ u t ∧ u t ≤ J), Interface.Probes b ε hor d J (Readout.sample u hu)
      (cutO d ρ (bin J (m^2))) (cutV b ε hor d τ (bin J (m^2))) 8) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ) {γ : HB d J} (hγ : γ ∈ Tz d J) {κ : ℝ} (hκ : 0 ≤ κ)
    (hr : ∀ s s' e e' (k l : Fin (m^2)), ‖rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ - rc b ε P hor c R₀ N f o m e s k γ * rc b ε P hor c R₀ N f o m e' s' l γ‖ ≤ κ) :
    ‖er b ε P hor c R₀ N ρ τ a f o m γ‖ ≤ (Fintype.card (Link d))^2 * (∑ α : Lab' b ε P hor d J c R₀ N, F α.1) * κ := by
  refine avB_le fun s s' => ?_
  have one (e e' : Link d) : ‖∑ α : Lab' b ε P hor d J c R₀ N, ∑ k : Fin (m^2), ∑ l : Fin (m^2), uu b ε P hor c R₀ N ρ τ a m s s' k l α e e' γ *
      (rr b ε P hor c R₀ N f o m 1 e s k γ * rr b ε P hor c R₀ N f o m 1 e' s' l γ - rc b ε P hor c R₀ N f o m e s k γ * rc b ε P hor c R₀ N f o m e' s' l γ)‖ ≤ (∑ α : Lab' b ε P hor d J c R₀ N, F α.1) * κ := by
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (uu_sum (a := a) h8 hm hp s s' α e e' hγ) hκ)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hr s s' e e' k l) (norm_nonneg _)
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (Fintype.card (Link d) * ((∑ α : Lab' b ε P hor d J c R₀ N, F α.1) * κ)) fun e _ =>
    (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun e' _ => one e e').trans ?_)).trans ?_)
  · rw [Finset.card_univ, nsmul_eq_mul]
  · rw [Finset.card_univ, nsmul_eq_mul]; exact le_of_eq (by ring)
end sums
end FH.V84KB
#print axioms FH.V84KB.zero_split
#print axioms FH.V84KB.er_bd
#print axioms FH.V84KB.uu_sum

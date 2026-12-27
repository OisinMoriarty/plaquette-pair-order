/-
K9_Clamp. The density times of (H19) and (H22) leave the closed unit cell of
their bin by at most J/m. `ctime` moves them back into the cell; at almost
every history the density does not notice this in the limit, the circle being
closed at 0 = J (`osc`). `row_bound`: at a time of the closed cell the row is
below every bound of the readouts on (0,1].
-/
import FH.K9_Bare

open MeasureTheory Filter FH.C Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.K9
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P FH.C86Q FH.C86Q.TT FH.V84S
open RQ (EarlierT)
open FH.C86Q.Wire (H9T)

/-! ### times -/
/-- before wrapping: left end of the bin plus the shift -/
def rawk (J m : ℕ) (cc : ℝ) (r : Bool) (k : ℕ) : ℝ := lft J (m^2) k + V84S.sgn r * ((J:ℝ) / (m*cc))
/-- the unit cell of a bin, for J | m -/
def ucell (J m k : ℕ) : ℕ := k / (m^2 / J)
/-- the time moved into the closed cell n -/
def ctime (n : ℕ) (w : ℝ) : ℝ := max n (min (n+1) w)

theorem ctime_mem (n : ℕ) (w : ℝ) : (n:ℝ) ≤ ctime n w ∧ ctime n w ≤ n + 1 :=
  ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

section times
variable {J m : ℕ} (hJ : 0 < J) (hm : 0 < m) (hd : J ∣ m)
include hJ hm hd
theorem mdiv : ∃ M : ℕ, 0 < M ∧ m^2 = M * J ∧ m^2 / J = M := by
  obtain ⟨n, rfl⟩ := hd
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · simp [h0] at hm
    · exact h0
  refine ⟨J*n^2, by positivity, by ring, ?_⟩
  rw [show (J*n)^2 = (J*n^2) * J by ring]
  exact Nat.mul_div_cancel _ hJ

theorem ucell_lt {k : ℕ} (hk : k < m^2) : ucell J m k < J := by
  obtain ⟨M, h0, h1, h2⟩ := mdiv hJ hm hd
  unfold ucell; rw [h2]
  exact (Nat.div_lt_iff_lt_mul h0).2 (by rw [mul_comm, ← h1]; exact hk)

/-- the whole bin k lies in its unit cell -/
theorem bin_cell (k : ℕ) : (ucell J m k : ℝ) ≤ lft J (m^2) k ∧ lft J (m^2) k + (J:ℝ)/(m^2:ℕ) ≤ ucell J m k + 1 := by
  obtain ⟨M, h0, h1, h2⟩ := mdiv hJ hm hd
  have M0 : (0:ℝ) < M := by exact_mod_cast h0
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have e1 : lft J (m^2) k = k / M := by
    unfold lft; rw [h1]; push_cast; field_simp
  have e2 : (J:ℝ)/(m^2:ℕ) = 1 / M := by rw [h1]; push_cast; field_simp
  rw [e1, e2]
  unfold ucell; rw [h2]
  constructor
  · rw [le_div_iff₀ M0]; exact_mod_cast Nat.div_mul_le_self k M
  · rw [← add_div, div_le_iff₀ M0]
    have := Nat.lt_div_mul_add (a := k) h0
    have h3 : k + 1 ≤ (k / M + 1) * M := by rw [add_mul, one_mul]; omega
    exact_mod_cast h3

theorem raw_cell {cc : ℝ} (hc : 1 ≤ cc) (r : Bool) (k : ℕ) :
    (ucell J m k : ℝ) - J/m ≤ rawk J m cc r k ∧ rawk J m cc r k < ucell J m k + 1 + J/m := by
  obtain ⟨a, a'⟩ := bin_cell hJ hm hd k
  have m0 : (0:ℝ) < m := by exact_mod_cast hm
  have J0 : (0:ℝ) < J := by exact_mod_cast hJ
  have p1 : (J:ℝ)/(m*cc) ≤ J/m := div_le_div_of_nonneg_left J0.le m0 (le_mul_of_one_le_right m0.le hc)
  have p0 : (0:ℝ) < (J:ℝ)/(m*cc) := by positivity
  have p2 : (0:ℝ) < (J:ℝ)/(m^2:ℕ) := by positivity
  unfold rawk
  cases r <;> simp only [V84S.sgn, if_true, Bool.false_eq_true, if_false] <;> constructor <;> linarith
end times

theorem wrap_add {J w : ℝ} (hJ : 0 < J) (h0 : -J ≤ w) (h1 : w < 0) : FH.V84T.wrap J w = w + J := by
  have : FH.V84T.wrap J w = FH.V84T.wrap J (w+J) := by
    unfold FH.V84T.wrap
    rw [add_div, div_self hJ.ne', Int.fract_add_one]
  rw [this]; exact FH.V84T.wrap_self (by linarith) (by linarith)
theorem wrap_sub {J w : ℝ} (hJ : 0 < J) (h0 : J ≤ w) (h1 : w < 2*J) : FH.V84T.wrap J w = w - J := by
  have : FH.V84T.wrap J w = FH.V84T.wrap J (w-J) := by
    unfold FH.V84T.wrap
    rw [sub_div, div_self hJ.ne', Int.fract_sub_one]
  rw [this]; exact FH.V84T.wrap_self (by linarith) (by linarith)

/-! ### densities -/
variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}

variable (b ε P hor J c R₀ N) in
/-- `Vc` as a total function of the time -/
def Vt (f : HI.Site d → ℝ) (u : ℝ) (γ : HB d J) : ℂ := if h : 0 ≤ u ∧ u ≤ J then Vc b ε P hor c R₀ N f u h γ else 0

theorem Vt_in (f : HI.Site d → ℝ) {u : ℝ} (h : 0 ≤ u ∧ u ≤ J) (γ : HB d J) : Vt b ε P hor J c R₀ N f u γ = Vc b ε P hor c R₀ N f u h γ := dif_pos h

theorem cell_mem (k : Fin J) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) : 0 ≤ (k:ℝ) + s ∧ (k:ℝ) + s ≤ J := by
  have k0 : (0:ℝ) ≤ (k:ℕ) := Nat.cast_nonneg _
  have kJ : ((k:ℕ):ℝ) + 1 ≤ J := by exact_mod_cast k.isLt
  constructor <;> linarith [hs.1, hs.2]

theorem Vt_cell (hD : D.Good) (h₂ : 2 ≤ d) (k : Fin J) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (f : HI.Site d → ℝ) (γ : HB d J) :
    Vt b ε P hor J c R₀ N f (k+s) γ = ((∑ x, f x * (C86.core b ε P hor d J c R₀ N h₂ k γ).1 x s : ℝ) : ℂ) := by
  rw [Vt_in f (cell_mem k hs)]
  exact Vc_cell hD h₂ k hs f _ rfl γ

theorem Vt_seam {γ : HB d J} (hc : cls J γ.1) (f : HI.Site d → ℝ) : Vt b ε P hor J c R₀ N f 0 γ = Vt b ε P hor J c R₀ N f J γ := by
  have j0 := (Jpos J).le
  rw [Vt_in f ⟨le_rfl, j0⟩, Vt_in f ⟨j0, le_rfl⟩]
  exact Vc_seam hc f _ _ (.inr (.inl ⟨rfl, rfl⟩))

section lim
variable (q : Couplings b ε hor d) (h₂ : 2 ≤ d)
local notation "𝐐" => path b ε P hor d J c R₀ N q h₂
local notation "𝐕" => Vt b ε P hor J c R₀ N
variable {Cs δ₀ : ℝ} (hD : D.Good) (h : EarlierT b ε P hor d J c R₀ A N) (hm : AllMom b ε P hor d J c R₀ N)
  (hloc : LocT b ε hor d q h₂ P J c R₀ N) (h9 : H9T b ε P hor d J c R₀ N q h₂ Cs δ₀)
  (hν : 0 < c.ν) (hδ : 0 ≤ δ₀) (hC : 0 ≤ Cs)
include hD h hm hloc h9 hν hδ hC

/-- continuity at the integer times, uniform in the cell -/
theorem ends {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (f : HI.Site d → ℝ) {δ : ℝ} (hδ' : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ k : Fin J, (∀ s, 0 ≤ s → s < η → s ≤ 1 → ‖𝐕 f (k+s) γ - 𝐕 f k γ‖ ≤ δ) ∧
      ∀ s, 1 - η < s → 0 ≤ s → s ≤ 1 → ‖𝐕 f (k+s) γ - 𝐕 f (k+1) γ‖ ≤ δ := by
  have one (k : Fin J) : ∃ η : ℝ, 0 < η ∧ (∀ s, 0 ≤ s → s < η → s ≤ 1 → ‖𝐕 f (k+s) γ - 𝐕 f k γ‖ ≤ δ) ∧
      ∀ s, 1 - η < s → 0 ≤ s → s ≤ 1 → ‖𝐕 f (k+s) γ - 𝐕 f (k+1) γ‖ ≤ δ := by
    let g : ℝ → ℂ := fun s => ((∑ x, f x * (𝐐).B x k s γ : ℝ) : ℂ)
    have eg {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) : 𝐕 f (k+s) γ = g s := Vt_cell hD h₂ k hs f γ
    have r : Tendsto g (𝓝[>] 0) (𝓝 (g 0)) := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_finset_sum _ fun x _ => (B_right q h₂ hD h hm hloc h9 hν hδ hC hγ k x le_rfl one_pos).const_mul _)
    have l : Tendsto g (𝓝[<] 1) (𝓝 (g 1)) := (Complex.continuous_ofReal.tendsto _).comp
      (tendsto_finset_sum _ fun x _ => (seam_at q h₂ hD h hm hloc h9 hν hδ hC hγ k x).1.const_mul _)
    obtain ⟨a, a0, ha⟩ := Metric.mem_nhdsWithin_iff.1 (r (Metric.closedBall_mem_nhds _ hδ'))
    obtain ⟨a', a0', ha'⟩ := Metric.mem_nhdsWithin_iff.1 (l (Metric.closedBall_mem_nhds _ hδ'))
    refine ⟨min a a', lt_min a0 a0', fun s s0 s1 s2 => ?_, fun s s1 s0 s2 => ?_⟩
    · have e0 : 𝐕 f k γ = g 0 := by rw [← eg ⟨le_rfl, zero_le_one⟩, add_zero]
      rw [eg ⟨s0, s2⟩, e0]
      rcases s0.eq_or_lt with rfl | s0
      · simp [hδ'.le]
      · have := ha ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos s0]; exact s1.trans_le (min_le_left _ _), s0⟩
        simpa [dist_eq_norm] using this
    · rw [eg ⟨s0, s2⟩, eg ⟨zero_le_one, le_rfl⟩]
      rcases s2.eq_or_lt with rfl | s2
      · simp [hδ'.le]
      · have := ha' ⟨by
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]
          linarith [min_le_right a a'], s2⟩
        simpa [dist_eq_norm] using this
  choose η h0 h1 using one
  have ne : (Finset.univ : Finset (Fin J)).Nonempty := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne J)⟩, Finset.mem_univ _⟩
  refine ⟨Finset.univ.inf' ne η, (Finset.lt_inf'_iff _).2 fun k _ => h0 k, fun k => ⟨fun s a a' => ?_, fun s a => ?_⟩⟩
  · exact (h1 k).1 s a (a'.trans_le (Finset.inf'_le _ (Finset.mem_univ k)))
  · exact (h1 k).2 s (by linarith [Finset.inf'_le η (Finset.mem_univ k)])

/-- **clamping costs nothing in the limit**, uniformly in the bins; J | m -/
theorem osc {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (hc : cls J γ.1) (f : HI.Site d → ℝ) {δ : ℝ} (hδ' : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, J ∣ m → ∀ (cc : ℝ), 1 ≤ cc → ∀ r (k : ℕ), k < m^2 →
      ‖𝐕 f (V84S.pt J m cc r k) γ - 𝐕 f (ctime (ucell J m k) (rawk J m cc r k)) γ‖ ≤ δ := by
  obtain ⟨η, η0, H⟩ := ends q h₂ hD h hm hloc h9 hν hδ hC hγ f hδ'
  have j0 := Jpos J
  have hJ : 0 < J := by exact_mod_cast j0
  have j1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have t := (tendsto_const_div_atTop_nhds_zero_nat (J:ℝ)).eventually (gt_mem_nhds (lt_min η0 one_pos))
  filter_upwards [t, eventually_gt_atTop 0] with m t m0 hd cc hcc r k hk
  have t1 := t.trans_le (min_le_left _ _)
  have t2 := t.trans_le (min_le_right _ _)
  obtain ⟨lo, hi⟩ := raw_cell hJ m0 hd hcc r k
  have nJ := ucell_lt hJ m0 hd hk
  change ‖𝐕 f (FH.V84T.wrap J (rawk J m cc r k)) γ - _‖ ≤ δ
  revert lo hi nJ
  generalize rawk J m cc r k = w
  generalize ucell J m k = n
  intro lo hi nJ
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have n1 : (n:ℝ) + 1 ≤ J := by exact_mod_cast nJ
  rcases lt_or_ge w n with a | a
  · have e : ctime n w = n := by unfold ctime; rw [min_eq_right (by linarith), max_eq_left a.le]
    rw [e]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Nat.cast_zero] at *
      rw [wrap_add j0 (by linarith) a, Vt_seam hc]
      have := (H ⟨J-1, by omega⟩).2 (w+1) (by linarith) (by linarith) (by linarith)
      have cJ : ((J-1 : ℕ) : ℝ) = J - 1 := by rw [Nat.cast_sub hJ]; simp
      simp only [cJ] at this
      rwa [show (J:ℝ) - 1 + (w+1) = w + J by ring, show (J:ℝ) - 1 + 1 = J by ring] at this
    · have n2 : (1:ℝ) ≤ n := by exact_mod_cast hn
      rw [FH.V84T.wrap_self (by linarith) (by linarith)]
      have := (H ⟨n-1, by omega⟩).2 (w-n+1) (by linarith) (by linarith) (by linarith)
      have cJ : ((n-1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub hn]; simp
      simp only [cJ] at this
      rwa [show (n:ℝ) - 1 + (w-n+1) = w by ring, show (n:ℝ) - 1 + 1 = n by ring] at this
  · rcases le_or_gt w (n+1) with a' | a'
    · have e : ctime n w = w := by unfold ctime; rw [min_eq_right a', max_eq_right a]
      rw [e]
      rcases (a'.trans n1).lt_or_eq with l | l
      · rw [FH.V84T.wrap_self (by linarith) l]; simp [hδ'.le]
      · rw [l, wrap_sub j0 le_rfl (by linarith), sub_self, Vt_seam hc]; simp [hδ'.le]
    · have e : ctime n w = n + 1 := by unfold ctime; rw [min_eq_left a'.le, max_eq_right (by linarith)]
      rw [e]
      rcases (Nat.succ_le_of_lt nJ).lt_or_eq with l | l
      · have l' : (n:ℝ) + 1 + 1 ≤ J := by exact_mod_cast l
        rw [FH.V84T.wrap_self (by linarith) (by linarith)]
        have := (H ⟨n+1, l⟩).1 (w-(n+1)) (by linarith) (by linarith) (by linarith)
        simp only [Nat.cast_add, Nat.cast_one] at this
        rwa [show (n:ℝ) + 1 + (w-(n+1)) = w by ring] at this
      · have l' : (n:ℝ) + 1 = J := by exact_mod_cast l
        rw [wrap_sub j0 (by linarith) (by linarith), l', ← Vt_seam hc]
        have := (H ⟨0, hJ⟩).1 (w-J) (by linarith) (by linarith) (by linarith)
        simpa using this

/-- **the bound asked by `J86S.Fixed`**, at every time of the closed cell -/
theorem row_bound {γ : HB d J} (hγ : Goods b ε P hor d J c R₀ N h₂ γ) (f : Link d → HI.Site d → ℝ) (o : Link d → ℝ)
    {r : J86S.Index 𝐐 → ℝ} (hr : J86S.Bounds 𝐐 f o γ r) (e : Link d) (k : Fin J) {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) :
    ‖𝐕 (f e) (k+s) γ - o e‖ ≤ r (e,k) := by
  have pos {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : ‖𝐕 (f e) (k+s) γ - o e‖ ≤ r (e,k) := by
    rw [Vt_cell hD h₂ k ⟨h0.le, h1⟩, ← Complex.ofReal_sub, Complex.norm_real]
    exact hr.read (e,k) s h0 h1 .right
  rcases hs.1.eq_or_lt with rfl | h0
  · refine le_of_forall_pos_le_add fun δ hδ' => ?_
    obtain ⟨η, η0, H⟩ := ends q h₂ hD h hm hloc h9 hν hδ hC hγ (f e) hδ'
    let s := min (η/2) 1
    have s0 : 0 < s := lt_min (by linarith) one_pos
    have s1 : s ≤ 1 := min_le_right _ _
    have a := (H k).1 s s0.le ((min_le_left _ _).trans_lt (by linarith)) s1
    have b' := pos s0 s1
    rw [add_zero]
    calc _ = ‖(𝐕 (f e) (k+s) γ - o e) - (𝐕 (f e) (k+s) γ - 𝐕 (f e) k γ)‖ := by congr 1; ring
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add b' a)
  · exact pos h0 hs.2
end lim
end FH.K9
#print axioms FH.K9.osc
#print axioms FH.K9.row_bound

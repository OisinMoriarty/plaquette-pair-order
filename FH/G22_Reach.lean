import FH.G22_Tail
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.G22
open FH FH.U FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22
open FH.M22 hiding room
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
   {μ : Mean} {H : Observer} {fl : FreeList} {o : Fin 3} {ι : Type} {I : Finset ι}
   {A B C D L M N T K W t u s d r e z α β γ σ κ δ ε : ℝ}
   {m n k j l : ℕ} {i p : Ix} {x : V3} {S : Finset Pos} {f : ι → Box}
variable {CA ξ Z : ℝ} {X : FHG.Fix3} {Cs ps : ℝ} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ} {U : Ultrafilter Trial}
variable {τ : Type} {J : Finset τ} {g : τ → Box}

theorem choose_level (p : 0 < c.a) (e : 0 < L) (z : c.a*2^j ≤ L)
    (s : 4096*L^2 ≤ c.a^2*c.D) (u : c.a*L ≤ 1/56) :
    ∃ k ≥ j, reach c k ∧ L ≤ c.a*2^k := by
  have a := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j))
  have y : (2:ℝ)^j ≤ 2*L/c.a := (le_div_iff₀ p).mpr (by linarith)
  obtain ⟨k,b,r⟩ := exists_nat_pow_near (a.trans y) (by norm_num : (1:ℝ)<2)
  have l : j ≤ k := by
    by_contra! v
    exact not_le.mpr r ((pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) v).trans y)
  have b' := (le_div_iff₀ p).mp b
  refine ⟨k,l,⟨?_,?_⟩,?_⟩
  · unfold place
    apply le_of_mul_le_mul_left _ (pow_pos p 2)
    have h := pow_le_pow_left₀ (by positivity) b' 2
    linarith
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_right b' p.le]
  · rw [pow_succ] at r;linarith [(div_lt_iff₀ p).mp r]

theorem can_reach (a : Accounts rk cs ws Z) (u : ∀ n, 0 ≤ (cs n).P.σ) (j : ℕ) (e : 0 < L) :
    ∀ᶠ m in atTop, ∃ k ≥ j, reach (cs m) k ∧ L ≤ (cs m).a*2^k := by
  have t := a.zero.mul_const (2^j)
  have b := a.zero.mul_const L
  rw [zero_mul] at t b
  filter_upwards [a.top.eventually_ge_atTop 1,t.eventually_le_const e,
    a.surface (4096*L^2)⁻¹ (by positivity),
    b.eventually_le_const (by norm_num : (0:ℝ)<1/56)] with m d x r k
  have p := one_pos.trans_le d
  refine choose_level (amp_pos _ _ p) e x ?_ k
  have z : (cs m).D^2 ≤ (cs m).D^(2+(cs m).P.σ) := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le d (by linarith [u m])
  apply le_of_mul_le_mul_right _ (pow_pos p 2)
  rw [inv_mul_eq_div,le_div_iff₀ (by positivity),time_eq] at r
  linarith [mul_le_mul_of_nonneg_right z (by positivity : 0 ≤ 4096*L^2)]

#print axioms can_reach
end FH.G22

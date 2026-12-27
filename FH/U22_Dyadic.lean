import FH.U22_Cutoff
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.U22
open FH FH.U FH.T FH.QG.SH.MF FH.QG.SH.MF.Tr FH.QG.SH.Gauge
open FH.V22 FH.G22 FH.S22 FH.T22
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {Y₀ : Fixd} {P : Params} {c : Case} {w : Wit} {f₀ : Flag}
    {h₀ : MHist} {V Q : Box} {fl : FreeList} {μ : Mean}
    {A B C D L M N K U V₀ q₀ t r u α β γ δ σ η κ ζ ε τ ξ kmax cq Cq Df0 CA : ℝ}
    {n j k d m l a b : ℕ} {p q z : Pos} {S : Finset Pos} {o : Fin 3}
    {F : Field} {H : Observer} {e f g W : Sheet} {R : Patch} {T : Tile}
    {ph : Phase} {X₀ v₀ : V3} {W₀ : R12.Panel}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q₁ : Vec → ℝ} {md : Mode} {ℓ : ℝ≥0∞} {X₁ : FHG.Fix3} {Cs ps : ℝ}
variable {s : ℝ}
variable {Z₀ : Factors}

theorem depth (h : FixOk Y₀) (k : Reach Y₀ c u) (p : 0 < δ)
    (b : δ ≤ 1/(R12.ratioK Y₀ * 2^n)) (d : 1 ≤ δ*c.D)
    (s : 512 ≤ c.D) (e : 256 ≤ u) :
    ∃ m : ℕ, Stage c u Y₀.d (2/δ) (2^m) ∧ (2:ℝ)^m ≤ δ*c.D ∧
      ∀ j < n, (2:ℝ)^m ≤ u/2^j := by
  obtain ⟨m,a,y⟩ := exists_nat_pow_near d (by norm_num : (1:ℝ)<2)
  rw [pow_succ] at y
  have z := R12.ratioK_pos h
  have v := k.side
  have r : (2:ℝ)^m ≤ u/2^n := by
    refine a.trans ((mul_le_mul b k.lower k.base.le (by positivity)).trans_eq ?_)
    field_simp
  refine ⟨m,⟨s,e,Nat.two_pow_pos _,?_,?_,k.short⟩,a,fun j hj =>
    r.trans (div_le_div_of_nonneg_left v.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) hj.le))⟩
  · push_cast
    exact (div_le_div_iff₀ (by positivity) p).mpr (by linarith)
  push_cast
  exact r.trans (div_le_self v.le (one_le_pow₀ (by norm_num)))

theorem side (h : FixOk Y₀) (p : SameP Y₀.P₀ c.P)
    (a : ExtraOkv c w.Q (Y₀.d*c.D) f₀) (v : u ∈ f₀.cnd.sides) : 256 ≤ u := by
  have t : 256 ≤ (c.P.B:ℝ) := by rw [p.2.2.2.2.2.2.2.2.1]; exact_mod_cast R12.grain h
  refine (t.trans a.2.2.1).trans ?_
  unfold Cnd.sides at v
  split at v
  · exact v.1
  exact (show u = f₀.r from v).ge

#print axioms depth
#print axioms side
end FH.U22

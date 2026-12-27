import FH.H22_Pins
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.H22
open FH FH.U FH.G22 FH.QG.SH.MF FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal
variable {c : Case} {w : Wit} {rk : RankRule} {Y : Fixd} {Q R : Box}
    {P : Params} {G : Graph} {lam : Record} {e : Fin G.E} {fl : FreeList}
    {φ ψ dφ dψ : Energy} {b : Subfield} {x y : Site} {a u : Node}
    {C D L M N T K W t s d r z α β γ σ κ δ ε : ℝ}
    {m n k j : ℕ} {U : Ultrafilter V22.Trial} {md : Mode} {ℓ : ℝ≥0∞}
    {cs : ℕ → Case} {ws : ℕ → Wit} {es : ℕ → Flag} {gg : ℕ → ℝ}
    {q : Vec → ℝ} {q₀ Df0 kmax cq Cq : ℝ}

def radius (Y : Fixd) (c : Case) := V22.increment Y c / c.a

theorem price_away (r : V22.Run rk Y Df0 kmax cq Cq cs ws es q q₀ ℓ md gg)
    (f : V22.Regular cs) (u : FixOk Y) (l : 0 ≤ L) (p : 0 < ε) (t : er (L+ε) < ℓ) :
    ∀ᶠ n in atTop, (cs n).Hact = ⊤ ∨ (cs n).D*L ≤ radius Y (cs n) := by
  have b := r.normal.sq.old
  filter_upwards [b.top.eventually (V22.little (V22.kappa_lt u) one_pos p 1),
    r.normal.lim.eventually (lt_mem_nhds t)] with n x h
  by_cases a : (cs n).Hact = ⊤
  · exact Or.inl a
  right
  have d := one_pos.trans (f.large n)
  have y := amp_pos (cs n).P (cs n).H d
  change 0 < (cs n).a at y
  have z : (cs n).D^(-(cs n).P.γ) ≤ (cs n).a := le_max_left .. 
  rw [one_mul,one_mul,Real.rpow_add_one d.ne',←(b.pri n).same.2.1] at x
  change er (L+ε) < (cs n).Hact / er ((cs n).a*(cs n).D) at h
  rw [ENNReal.lt_div_iff_mul_lt (by simp [mul_pos y d]) (by simp),
    ←ENNReal.ofReal_mul (by positivity)] at h
  have k := ENNReal.toReal_mono a h.le
  rw [ENNReal.toReal_ofReal (by positivity)] at k
  rw [radius,le_div_iff₀ y,V22.increment,V22.lifted]
  linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right z d.le) p.le]

#print axioms price_away
end FH.H22

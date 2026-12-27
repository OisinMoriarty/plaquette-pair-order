/-
FH.Ts17_Pair. Average both scaled traces at the same candidate. The regular-side indicator is kept inside the expectation for mixed placements.
-/
import FH.Ts17_Decay
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ts17
open FH FH.U FH.BP FH.E17
open Classical
local notation "er" => ENNReal.ofReal
variable {rk : RankRule} {X : Fixd} {Df0 Cb CA q c₀ κ₀ : ℝ}
    {ℓ : ℝ≥0∞} {md : Mode} {cs : ℕ → Case} {ws : ℕ → Wit} {gg : ℕ → ℝ}
open FH.Sv17 (cutoff)
variable {c : Case} {w : Wit} {r : Cnd} {C ε g : ℝ}

def Pair (rk : RankRule) (c : Case) (w : Wit) (r : Cnd) (ε : ℝ) :=
  w.EC rk c r (large rk c) ≤ er ε ∧ w.EC rk c r (fine rk c) ≤ er ε

theorem pair (hx : FixOk X) (hp : Rates c.P c.D (cutoff c))
    (ha : w.A c g ≤ CA*c.T) (hc : 0 < C)
    (pr : C*(|CA|+2)/cutoff c ≤ ε)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 →
      w.EC rk c r (trR rk c t) ≤
        er (C*(t^(1-c.P.σ)*Ahat X c w g/c.T + c.D^(2+2*c.P.σ)/c.T))) :
    Pair rk c w r ε := by
  have p := hp.lt
  have q := hp.one
  have a : 1 ≤ cutoff c ^ 18 := one_le_pow₀ q
  have b : (cutoff c ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ q)
  constructor
  · have m : (cutoff c)⁻¹ ≤ cutoff c ^ 18 := (inv_le_one_of_one_le₀ q).trans a
    have x := hp.price hx ha _ (by positivity) zero_le_one hc.le (by simp) m
    exact (upper (by positivity : 0 ≤ (cutoff c)⁻¹) 1 (h 1 one_pos le_rfl)).trans
      (ENNReal.ofReal_le_ofReal (x.trans pr))
  · have x := hp.price hx ha _ (by positivity) (by positivity) hc.le hp.high le_rfl
    exact (upper (by positivity : 0 ≤ cutoff c ^ 18) _ (h _ (by positivity) b)).trans
      (ENNReal.ofReal_le_ofReal (x.trans pr))

theorem both (hx : FixOk X) (hb : U.F_17bv rk X) (hc : 0 < c₀) (hk : 0 < κ₀) (Cb CA : ℝ) :
    ∃ d, ∀ q, 0 < q → ∀ ℓ md cs ws gg, U.WSqv rk X d Cb CA q ℓ md cs ws gg →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ r : Cnd, r.Ok (cs n).P (cs n).D c₀ κ₀ (ws n).Q →
        Pair rk (cs n) (ws n) r ε := by
  obtain ⟨d,t⟩ := hb Cb CA c₀ κ₀ hc hk
  refine ⟨d,?_⟩
  intro q hq ℓ md cs ws gg h ε he
  obtain ⟨C,p,e⟩ := t q hq ℓ
  have z := h.sq.old.top
  have l := (tendsto_rpow_atTop hx.g11.1).comp z
  filter_upwards [e md cs ws gg h,z.eventually (rates hx),
    l.eventually_ge_atTop (C*(|CA|+2)/ε)] with n b y u r hr
  have same := (h.sq.old.pri n).same
  have a := y _ same
  apply pair hx a (h.small n) p _ (b r hr)
  have v : C*(|CA|+2)/ε ≤ (cs n).D^X.P₀.σ := u
  rw [div_le_iff₀ he] at v
  unfold cutoff
  rw [div_le_iff₀ a.lt,same.2.2.1,mul_comm ε]
  exact v

#print axioms both
end FH.Ts17

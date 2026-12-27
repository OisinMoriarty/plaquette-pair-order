/-
FH.Ins_Choose. Sum over arbitrary distinguished sublists of ordinary moves. Unselected events may include pins.
-/
import FH.Ins_Labels
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.Ins
open FH FH.U FH.BP FH.DT.Charge
open Classical
local notation "er" => ENNReal.ofReal

variable {Q : Box} {G L : Graph} {P : Params} {rk : RankRule} {lam : Record}
  {n k : ℕ} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {Λ : ℝ}

open FH.HX.Cu FH.DR
open FH.HX.Sh (fib_append)
variable {ℓ M : List Ev}

variable {g : ℝ} {b : Fin 3 → ℝ} {Φ : MPot} {ext : ExtM}

open FH.HX.Sh (ms up_eq up_meas MM J J_mul J_le Sx ms_list ms_nodup)
variable {c : Case} {w : Wit}

open FH.HX.Sh (Sx_meas ne_ae' ind_t ind_f)
open FH.J17 (Legal coupon coupon_mm takeFlag forget flag_eq choose_flag)
variable {B r : ℝ} {f : FreeList → ℝ≥0∞}
  {W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞}

def Selects (Q : Box) (f : FreeList → ℝ≥0∞)
    (W : ∀ n : ℕ, (Fin n → ℝ) → (Fin n → FreeEvent) → ℝ≥0∞) : Prop :=
  ∀ (n : ℕ) (ts : Fin n → ℝ) (ev : Fin n → FreeEvent), ts ∈ simplex Q n → (∀ i, (ev i).ok Q.sites) →
    ∃ (m : ℕ) (s : Fin m → ℝ) (e : Fin m → FreeEvent), StrictMono s ∧ Legal Q e ∧
      (lst s e).Sublist (lst ts ev) ∧ f ⟨n,ts,ev⟩ ≤ W m s e

theorem find (hf : Selects Q f W) (q : ts ∈ simplex Q n) (a : ∀ i, (ev i).ok Q.sites) :
    ∃ L ≤ ms ts ev, f ⟨n,ts,ev⟩ ≤ coupon Q W L := by
  obtain ⟨m,s,e,d,u,p,b⟩ := hf _ _ _ q a
  rw [ms_list]
  refine ⟨(lst s e : Multiset Ev),Multiset.coe_le.mpr p.subperm,?_⟩
  unfold coupon lst
  rw [← ms_list,up_eq _ _ d,ind_t u,one_mul]
  exact b

def integral (c : Case) (w : Wit) (f : FreeList → ℝ≥0∞) :=
  ∑' n, ∑' ev, ∫⁻ ts in Sx w.Q.t0 w.Q.t1 n, (coeff c w w.G * base c w w.G n ts ev) * f ⟨n,ts,ev⟩

theorem choose (h : Valid rk c w Λ B) (p : ∀ n ev, Measurable fun ts => W n ts ev)
    (hf : Selects w.Q f W) :
    integral c w f ≤ BP.E B * sumW w.Q (rate c.P Λ) W := by
  refine le_trans ?_ (pay h p)
  let H := fun n ts ev => (coeff c w w.G * base c w w.G n ts ev) * f ⟨n,ts,ev⟩
  refine choose_flag (W:=H) (coupon_mm _ p) (total_mm h.hm h.pf w w.G) ?_
  intro n ts ev hs
  rw [total,up_eq _ _ hs.1]
  by_cases z : base c w w.G n ts ev = 0
  · exact ⟨0,zero_le _,by simp only [H,z,mul_zero,zero_mul]; exact zero_le _⟩
  obtain ⟨L,d,b⟩ := find hf hs (FH.Fin.weight_ne z).1
  exact ⟨L,d,(mul_comm _ _).le.trans (mul_le_mul_right' b _)⟩
#print axioms choose
end FH.Ins

/-
FH.F7_Edges. Change every edge charge and every flag premium without changing any trial outcome.
-/
import FH.FM8_First
import FH.SH_ICash
import FH.SH_PPressure
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.F7
open FH FH.U FH.BP FH.QG.SH.Gauge
open Classical
local notation "er" => ENNReal.ofReal

variable {P : Params} {Q : Box} {G : Graph} {lam : Record} {Φ : MPot} {ext : ExtM}
    {rk : RankRule} {rk₀ : B.RankRule} {F : Flag} {Fl : List Flag}
    {b : Fin 3 → ℝ} {g s r₀ d : ℝ} {H : ℝ≥0∞}

def lowerG (G : Graph) (d : ℝ) : Graph :=
  {G with edge := fun i => {G.edge i with charge := (G.edge i).charge - d}}

def Invariant (rk : RankRule) : Prop :=
  ∀ Q G d (e : Fin G.E), rk Q (lowerG G d) e = rk Q G e

theorem inv_of (hr : BR.RankLoc rk₀) : Invariant (W.rkF rk₀) := by
  intro Q G d e
  have s : BR.SameCross Q (W.toB (lowerG G d)) (W.toB G) := by constructor <;> intros <;> rfl
  exact congrFun (hr Q _ _ s) (e:ℕ)

theorem lower_ok (h : U.GraphOk Q G) (d : ℝ) : U.GraphOk Q (lowerG G d) :=
  ⟨⟨h.lab,h.kind,h.ends,h.src,h.inc,h.cap,h.dist,h.rule⟩,h.noiso,h.base,h.hist⟩

theorem cap_inv (a : Invariant rk) (Q : Box) (G : Graph) (d : ℝ) :
    capsOf rk Q (lowerG G d) = capsOf rk Q G := by
  have t : capOf rk Q (lowerG G d) = capOf rk Q G := by
    funext e
    unfold capOf
    rw [a Q G d e]
    rfl
  unfold capsOf
  rw [t]
  rfl

def raiseF (d : ℝ) (F : Flag) := {F with rho := F.rho+d}

theorem same_prob (a : Invariant rk) (P : Params) (H : ℝ≥0∞)
    (Q : Box) (w : Record) (G : Graph) (d : ℝ) (fl : FreeList) (F : Flag) :
    (raiseF d F).prob rk P H ⟨Q,w,lowerG G d,fl,false⟩ = F.prob rk P H ⟨Q,w,G,fl,false⟩ := by
  have e : ∀ R, candRec rk ⟨Q,w,lowerG G d,fl,false⟩ R =
      candRec rk ⟨Q,w,G,fl,false⟩ R := by
    intro R
    simp only [candRec,cap_inv a]
    rfl
  have m : (raiseF d F).padm rk P H ⟨Q,w,lowerG G d,fl,false⟩ =
      F.padm rk P H ⟨Q,w,G,fl,false⟩ := by
    unfold Flag.padm
    simp only [e]
    rfl
  unfold Flag.prob
  rw [m];rfl

theorem lower_price (G : Graph) (Q : Box) (d : ℝ) :
    price Q (lowerG G d) = price Q G - d*nFull Q G := by
  have e : d*nFull Q G = ∑ i, if Full Q G i then d else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm];rfl
  rw [e,price,price,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change (if Full Q G i then (G.edge i).charge-d else 0) = _
  split <;> simp
#print axioms same_prob
#print axioms lower_ok
#print axioms lower_price
end FH.F7

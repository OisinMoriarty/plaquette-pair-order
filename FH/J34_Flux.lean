/- On either time face the count deviation and absolute flux coincide:
   the readout never introduces temporal half-actions. -/
import FH.J34_Mobile
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J34
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}


open FH.HX.Cu.J9
open FH.QG.SH.Avg (Patch)
variable {E : Patch} {t s : ℝ} {x : Site}


open FH.J14 (Sample)
variable {G : Patch} {U X N : ℝ} {Φ : MPot}

open FH.J24 (wt face)
variable {i₀ : Fin 3} {L Rr : Patch} {D₀ : ℝ}

open FH.J25
variable {i₁ i₂ : Fin 3} {p : Bool}

open FH.J23 (Frame)
variable {η σ : ℝ}

open FH.J30
open FH.J22 (seg Starts)
variable {g : ℝ → Prop}

open FH.J31 (pre post)
open FH.DT (tick tick_mono tick_nn wsum wsum_add wsum_mono threshold)
open FH.J21 (hit extra)

open FH.J23 (pin line slots radius cell tile width addr)
open FH.J21 (levels)
open FH.HX.Sh (ind_t ind_f ind_le)
variable {H M : ℝ} {q : J23.Slot}

open FH.J33 (coeff coeffs tol tolerance bound power Proxy)


lemma lower (u : T.f.temporal = true) (P : Params) (W B : Box)
    (lam : Record) (ℓ : List Ev) :
    let R := J10.read W lam ℓ
    let w := if T.f = .tlo then R.wlo else R.whi
    |(NP B w T:ℝ) - P.ν*(T.sites B).card| = |flux P B R T| := by
  have z := J22.no_temporal u B W lam ℓ
  cases p : T.f <;> simp [p,Face.temporal] at u <;>
    simp [flux,p,z,sumDn]
  exact abs_sub_comm _ _

lemma detector {h x : ℝ} (p : 0 < h) (u : h ≤ 1) (q : 0 < r)
    (w : h*r^2 < |x|) :
    1 ≤ er (1/h^2) * er (hfun (x/r^2)) := by
  have a : h ≤ |x/r^2| := by
    rw [abs_div,abs_of_pos (by positivity : 0 < r^2), le_div_iff₀ (by positivity)]
    exact w.le
  have c : h^2 ≤ hfun (x/r^2) :=
    le_min ((pow_le_pow_left₀ p.le a 2).trans_eq (sq_abs _)) (by nlinarith)
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  rwa [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),one_mul]

lemma indicator (h : J22.Contact W B T) (u : T.f.temporal = true)
    (eq : E = (J22.rect B T).rel V) (p : 0 < P.h₀) (y : P.h₀ ≤ 1)
    (w : 0 < T.width B) (lam : Record) (ℓ : List Ev) :
    FH.HX.Sh.ind (Bad P P.h₀ B (J10.read W lam ℓ) T) ≤
      er (1/P.h₀^2) * er (hfun (flux P B (J10.read W lam ℓ) T/(T.width B)^2)) +
      J23.frozen E V lam ℓ := by
  by_cases a : Bad P P.h₀ B (J10.read W lam ℓ) T
  · rw [ind_t a]
    rw [Bad,if_pos u] at a
    dsimp only at a
    rcases a with a|a|a
    · rw [lower u P W B lam ℓ] at a
      exact (detector p y w a).trans le_self_add
    · exact (detector p y w a).trans le_self_add
    · rw [J23.frozen,ind_t (fun v => a (mobile h u eq v))]
      exact le_add_self
  · rw [ind_f a]; exact zero_le _

end FH.J34
#print axioms FH.J34.indicator

/- Full registration for every orientation. -/
import FH.J22_Spatial
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J22
open FH FH.DR FH.HX.Cu FH.J10 FH.J9 FH.J12 Classical
open FH.J21 (Grid Panel px py)
open FH.QG.SH.Avg (Patch)
local notation "er" => ENNReal.ofReal
variable {Q V B W : Box} {S : State} {P P₀ : Params}
  {c : DConst} {A : PriorPreds} {R : Run A P₀ c}
  {lam : Record} {b z v : V3_D} {n k cp j l m i : ℕ} {hk : 5 ≤ k}
  {ℓ : List Ev} {o : Site} {a d ω r D θ C : ℝ}
  {T : Tile} {f : Face} {e : Ev}



lemma register (h : Contact W B T) (nt : Starts W ℓ) (ok : Moves Q ℓ)
    (V : Box) (P : Params) (lam : Record) :
    flux P B (J10.read W lam ℓ) T =
      sgn T.f * ((rect B T).rel V).flux P lam V ℓ := by
  cases u : T.f.temporal
  · exact spatial h u nt ok V P lam
  · exact temporal h u V P lam ℓ

lemma dot (T : Tile) (B : Box) (v : V3_D) :
    T.f.dot v = sgn T.f * v (rect B T).dir := by
  cases p : T.f <;> simp [Face.dot,sgn,rect,p]

lemma bill (h : Contact W B T) (nt : Starts W ℓ) (ok : Moves Q ℓ)
    (V : Box) (P : Params) (lam : Record) (a r : ℝ) (v : V3_D) :
    hfun (flux P B (J10.read W lam ℓ) T / r^2 - a * T.f.dot v) =
      hfun (((rect B T).rel V).flux P lam V ℓ / r^2 - a * v ((rect B T).rel V).dir) := by
  rw [register h nt ok V P lam,dot T B v,mul_div_assoc,mul_left_comm a,← mul_sub]
  change hfun (sgn T.f * _) = hfun (_ - a * v (rect B T).dir)
  cases p : T.f <;> simp [sgn,hfun,-neg_sub]

lemma raw (h : Contact W B T) (nt : Starts W ℓ) (ok : Moves Q ℓ)
    (V : Box) (P : Params) (lam : Record) (r : ℝ) :
    hfun (flux P B (J10.read W lam ℓ) T / r^2) =
      hfun (((rect B T).rel V).flux P lam V ℓ / r^2) := by
  simpa using bill h nt ok V P lam 0 r 0

end FH.J22
#print axioms FH.J22.register
#print axioms FH.J22.bill

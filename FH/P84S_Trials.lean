/-
Transport of an entire trial list. The convention is drawn once and
moved once. The cube draws are independent conditional on it.
-/
import FH.P84S_BoxLaw
open FH.PA FH.PB FH.R6 MeasureTheory
noncomputable section
namespace FH.P84S.Motion
variable {n : ℕ} [NeZero n] {m : Motion} {a a' : Triple} {R : ℝ}

theorem trials (P : Params) (k : ℕ) (law : m.Lawful) (ha : m.AR n a a')
    (h3 : 3000 ≤ R) (hn : 200 * R ≤ n) (hB : Bl a (2*R) ⊆ m.frame n) :
    IsProbabilityMeasure ((pmC n n P true).trLaw a R k) ∧
    FH.CN.TrC ((pmC n n P true).trLaw a R k) ((pmC n n P true).trLaw a' R k)
      (fun q q' => ∀ i, m.CR n (q.2 i).1 (q'.2 i).1 ∧
        cls' (q.2 i).1 ⊆ Bl (d:=n) (J:=n) a (2*R) ∧
        ∀ z ∈ Bl (d:=n) (J:=n) a (R/20), 0 < dep (q.2 i).1 z) := by
  let M := pmC n n P true
  obtain ⟨γ,h₁,h₂⟩ := law
  have prob := fun c => lawC (d:=n) (J:=n) c a h3 (le_min hn hn)
  obtain ⟨p,ae⟩ := FH.CN.tr_ae M a R k (fun c => (prob c).1)
    (p:=fun Q : CbB n n => Tb a R Q.1) (fun c => (prob c).2)
  haveI hp : IsProbabilityMeasure (M.trLaw a R k) := ⟨p⟩
  haveI fin : ∀ c, IsFiniteMeasure (M.law c a R) :=
    fun c => FH.SY.lawC_fin (d:=n) (J:=n) a R c
  haveI fin' : ∀ c, IsFiniteMeasure (M.law c a' R) :=
    fun c => FH.SY.lawC_fin (d:=n) (J:=n) a' R c
  have hE : Measurable γ.convention := measurable_of_countable _
  have hE' : Measurable γ.convention.symm := measurable_of_countable _
  let φ := γ.onTorus n n
  let T := FH.SY.trE (M:=M) φ γ.convention hE hE' k
  have e : ∀ c, (M.law c a R).map φ = M.law (γ.convention c) a' R := by
    intro c
    rw [ha.1,← h₁ a]
    exact γ.law_pmC P true c a R
  refine ⟨hp,_,_,_,hp,id,T,FH.CN.ME.id,FH.CN.ME.equiv T,Measure.map_id,
    map_trials (M:=M) k φ γ.convention hE hE' e,?_⟩
  exact ae.mono fun q h i => sampled ha h3 hn hB (q:=q.2 i) (q':=(T q).2 i)
    (h₂ _) (h i)

end FH.P84S.Motion
#print axioms FH.P84S.Motion.trials

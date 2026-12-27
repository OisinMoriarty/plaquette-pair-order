import FH.P84T_Ends
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace P84T
open FH FH.RiskH.Translate Classical

variable {Q : Box} {a : Site} {j : ℤ} {l m : Record} {P : Params} {H : ℝ≥0∞}
  {F : FHG.Flag} {R R' : Box → Record}

theorem undo (a : Site) (j : ℤ) (Q : Box) : shift (-a) (-j) (shift a j Q) = Q := by
  simp [shift]

theorem undo_act (a : Site) (j : ℤ) (A : Action) : move (-a) (-j) (move a j A) = A := by
  have t : tag (-a) (-j) A.f (tag a j A.f A.foot) = A.foot := by
    cases A.f <;> simp [tag]
  simp [move,t]

theorem reverse (h : Related Q a j l m) :
    Related (shift a j Q) (-a) (-j) m l := by
  have s {u v : Word} (e : same Q a u v) : same (shift a j Q) (-a) v u := by
    intro x hx
    have y : x + -a ∈ Q.sites := (site (a:=a) (j:=j) _).mp (by simpa)
    simpa using (e _ y).symm
  refine ⟨s h.lo,s h.hi,?_⟩
  have r := (h.acts.map (move (-a) (-j))).symm
  simpa [List.map_map,Function.comp_def,undo_act] using r

theorem admission (h : Related Q a j l m) :
    Admitted P H (shift a j Q) m ↔ Admitted P H Q l := by
  refine ⟨fun g => ?_,h.admitted⟩
  simpa only [undo] using (reverse h).admitted g

def phase (a : Site) : Phase ≃ Phase where
  toFun := adjust (-a)
  invFun := adjust a
  left_inv ph := by simp [adjust]
  right_inv ph := by simp [adjust]

def relocate (a : Site) (j : ℤ) (F : FHG.Flag) : FHG.Flag :=
  { F with x := F.x + point a j, law := fun ph => F.law (adjust a ph) }

theorem law (a : Site) (j : ℤ) (F : FHG.Flag) :
    ∑' ph, (relocate a j F).law ph = ∑' ph, F.law ph :=
  (phase a).symm.tsum_eq F.law

theorem placement (a : Site) (j : ℤ) (F : FHG.Flag) (ph : Phase) (u : ℝ) (v : FHG.V3) :
    FHG.cand (phase a ph) (relocate a j F).x u v = shift a j (FHG.cand ph F.x u v) := by
  have e : adjust a (phase a ph) = ph := (phase a).left_inv ph
  simpa only [e,relocate] using (candidate a j (phase a ph) F.x u v).symm

def Reads (F : FHG.Flag) (Q : Box) :=
  ∃ ph u v, u ∈ Set.Icc F.r (2*F.r) ∧ v ∈ FHG.cubeS (1/8) u ∧ Q = FHG.cand ph F.x u v

theorem mean (hr : 0 ≤ F.r) {f f' : Box → ℝ≥0∞}
    (e : ∀ Q, Reads F Q → f' (shift a j Q) = f Q) :
    (relocate a j F).avg f' = F.avg f := by
  have p (ph : Phase) (u : ℝ) (hu : u ∈ Set.Icc F.r (2*F.r)) :
      FHG.placeE (1/8) u (fun v => f' (FHG.cand (phase a ph) (relocate a j F).x u v)) =
      FHG.placeE (1/8) u (fun v => f (FHG.cand ph F.x u v)) := by
    unfold FHG.placeE
    congr 1
    refine setLIntegral_congr_fun (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)) ?_
    intro v hv
    dsimp only; rw [placement,e _ ⟨ph,u,v,hu,hv,rfl⟩]
  unfold FHG.Flag.avg
  rw [← (phase a).tsum_eq]
  refine tsum_congr fun ph => ?_
  have eq : (relocate a j F).law (phase a ph) = F.law ph :=
    congrArg F.law ((phase a).left_inv ph)
  rw [eq,show (relocate a j F).rnd = F.rnd from rfl,show (relocate a j F).r = F.r from rfl]
  split
  · congr 2
    exact setLIntegral_congr_fun measurableSet_Icc (p ph)
  rw [p ph _ ⟨le_rfl,by linarith⟩]

theorem flag (hr : 0 ≤ F.r) (e : ∀ Q, Reads F Q → Related Q a j (R Q) (R' (shift a j Q))) :
    (relocate a j F).probR P H R' = F.probR P H R := by
  have m : (relocate a j F).padmR P H R' = F.padmR P H R := by
    apply mean hr
    intro Q h
    simp only [admission (e Q h)]
  rw [FHG.Flag.probR,FHG.Flag.probR,m]
  rfl

#print axioms reverse
#print axioms admission
#print axioms law
#print axioms placement
#print axioms mean
#print axioms flag

/-- A comparison of actual torus and inner flag tests, isolating only
the endpoint matching, the two boundary words and the free half-actions. -/
theorem torus_flag (h : FHG.THist) (z : FHG.MHist) (hr : 0 ≤ F.r)
    (p : ∀ Q, Reads F Q →
      Pairs Q a j (FHG.liftG h.d h.J h.G) z.G ∧
      same Q a (wordAt h.lift.w h.lift.acts Q.t0) (z.word (shift a j Q).t0) ∧
      same Q a (wordAt h.lift.w h.lift.acts Q.t1) (z.word (shift a j Q).t1) ∧
      (FHG.halves (shift a j Q) z.fl).Perm ((FHG.halves Q h.liftFl).map (move a j))) :
    (relocate a j F).prob actual P H z = F.probR P H (h.rec' actual) := by
  apply flag hr
  intro Q hu
  obtain ⟨c,lo,hi,x⟩ := p Q hu
  exact c.record lo hi x

#print axioms torus_flag
end P84T

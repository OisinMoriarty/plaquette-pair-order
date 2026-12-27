/-
C86Q_Events. The first response of the actual torus potential to one event
probe of arbitrary real slope. `resp s` is a real number defined by the
recursion of C86P at a fixed history; it is the leg of every probed jet in
which the slope s occurs, whatever the other probes. It is additive in the
slope as soon as the jets are integrable (group A of H.13 (modules W13_*, W13L_*)'s `Moments`).
-/
import FH.C86_Interface

open MeasureTheory Filter FH.C
noncomputable section
namespace FH.C86Q
open Classical FH.PA FH.PB FH.R6 FH.HI FH.AR FH.W13 FH.C86Z FH.C86F FH.C86P
open FH.C86P.Physical (Earlier Lists)

variable {D : Local} {b : SBas D} {ε : ℝ} {P : Params} {hor : Bool}
  {d J : ℕ} [NeZero d] [NeZero J] {c : Cst} {R₀ A : ℝ} {N : ℕ}


/-- One real event probe: the slope at an ordinary event and at a vertex. -/
structure Slope (b : SBas D) (ε : ℝ) (hor : Bool) (d : ℕ) [NeZero d] where
  o : ℝ → Ac d → ℝ
  w : ℝ → (Ysy b ε hor d).V → ℝ

/-- the ordinary events carry the probe, marks never do -/
def ordv (s : Slope b ε hor d) (u : ℝ) : Ac d → ℝ
  | .inl a => s.o u (.inl a)
  | .inr _ => 0

/-- events of the base Q -/
def evIn (Q : CbB d J) (γ : HB d J) (s : Slope b ε hor d) : ℝ :=
  ∑ j, if inA Q.1 J (γ.1.2 j,γ.1.1.2.2 j) then ordv s (γ.1.2 j) (γ.1.1.2.2 j) else 0

/-- vertices of a label -/
def evOut (a : ((C86Z.Physical.init b ε P hor d J c.κ)).ι) (θ : (((C86Z.Physical.init b ε P hor d J c.κ)).lab a).Θ₀) (s : Slope b ε hor d) : ℝ :=
  ∑ i : Fin θ.1.1.1, s.w (θ.1.2 i) (θ.1.1.2.1 i)

variable {V E : Type}

def law (P : Params) (J : ℕ) [NeZero J] (h : ℝ → ℝ) (X : V → Slope b ε hor d) (Y : E → Slope b ε hor d) :
    Cube.Law (pmC d J P hor) V E where
  proxy Q _ γ _ := (fun x u => h u * evIn Q γ (X x), fun e u => h u * evIn Q γ (Y e))
  wall _ _ := 0

def marks (h : ℝ → ℝ) (X : V → Slope b ε hor d) (Y : E → Slope b ε hor d) :
    Cube.Marks V E (C86Z.Physical.init b ε P hor d J c.κ) :=
  fun a _ _ θ _ => (fun x u => h u * evOut (P := P) (J := J) (c := c) a θ (X x),
    fun e u => h u * evOut (P := P) (J := J) (c := c) a θ (Y e))

/-! ### comparison with a leg of any probed jet -/

variable {T E' : Type} [Fintype T] [Fintype E']

/-- the coordinate e' of the family (ρ,τ) is the slope s times the phase z -/
structure Carries (ρ : ℝ → Ac d → E' → ℂ) (τ : ℝ → (Ysy b ε hor d).V → E' → ℂ) (e' : E') (z : ℂ)
    (s : Slope b ε hor d) : Prop where
  ord : ∀ u a, ρ u (.inl a) e' = z * (s.o u (.inl a) : ℂ)
  ver : ∀ u v, τ u v e' = C86Z.Physical.factor b ε hor d 0 v * (z * (s.w u v : ℂ))

variable {ρ : ℝ → Ac d → E' → ℂ} {τ : ℝ → (Ysy b ε hor d).V → E' → ℂ} {r : Readout J T}

omit [Fintype T] in
theorem leg_path {ι : Type*} [Fintype ι] [Fintype T] (i : Fin 4) (e' : E') (z y : ℂ) (f : T → Pl d → ℂ)
    (β : ι → ℂ) (g : ι → E' → ℂ) (w : ι → ℝ) (h : ∀ j, g j e' = β j * (y * (w j : ℂ))) :
    FactorLeg i (Sum.inr e' : C86Z.Coord T (Pl d) E') (pathJ z f β g 0) (y * ((∑ j, w j : ℝ) : ℂ)) := by
  have hh := FactorLeg.path i (Sum.inr e' : C86Z.Coord T (Pl d) E') z f β g (fun j => y * (w j : ℂ)) h
  rw [show exposure f (Sum.inr e' : C86Z.Coord T (Pl d) E') = 0 from rfl, zero_add,
    ← Finset.mul_sum, ← Complex.ofReal_sum] at hh
  exact hh

variable {k : Pick (C86Z.Coord T (Pl d) E') V E} {e' : E'} {z : ℂ} {s : Slope b ε hor d}

theorem carries_in (ha : k.a = .inr e') (hs : Carries ρ τ e' z s) (H : Cube.Law (pmC d J P hor) V E)
    (hv : ∀ Q e γ G, k.value (H.proxy Q e γ G) = z * (evIn Q γ s : ℂ)) :
    InputFits k (C86Z.Physical.inside P hor d J r ρ 0) H := by
  intro Q e _ G
  refine Eventually.of_forall fun γ => ?_
  refine FactorLeg.fits ?_ ((zero_path _ _ _ _).trans (by simp))
  rw [hv, ha]
  refine leg_path k.i e' 1 z _ _ _ _ fun j => ?_
  unfold C86Z.Physical.ordinary
  generalize γ.1.1.2.2 j = a
  by_cases hA : inA Q.1 J (γ.1.2 j,a)
  · rw [if_pos hA, if_pos hA, one_mul]
    cases a with
    | inl a => exact hs.ord _ _
    | inr a => simp [ordv]
  · rw [if_neg hA, if_neg hA]; simp

theorem carries_out (hD : D.Good) (ha : k.a = .inr e') (hs : Carries ρ τ e' z s)
    (Z : Cube.Marks V E (C86Z.Physical.init b ε P hor d J c.κ))
    (hv : ∀ a γ G θ t, k.value (Z a γ G θ t) = z * (evOut (P := P) (J := J) (c := c) a θ s : ℂ)) :
    StartFits k (C86Z.Physical.primaryJ b ε P hor d J c.κ r τ 0) Z := by
  intro a γ G θ t
  refine FactorLeg.fits ?_ ?_
  · rw [hv, ha]
    exact leg_path k.i e' _ z _ _ _ _ fun j => hs.ver _ _
  · refine (C86Z.Physical.primary_proj b ε P hor d J c.κ r τ a γ G θ t).trans ?_
    exact Complex.ext rfl (C86P.Physical.realStart b ε P hor d J c.κ hD a γ G θ t)

/-! ### one probe -/

/-- The response of the corrections of the chosen supports to one probe:
`.1` read as a real (l type) probe, `.2` as an imaginary (a or z type) one.
`resp_eq` shows that both are the same number. -/
def raw (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (s : Slope b ε hor d) (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (G : ML (pmC d J P hor)) :
    Kernels Unit Unit :=
  (realFibre (Cube.run c R₀ (law P J (fun _ => 1) (fun _ : Unit => s) (fun _ : Unit => s))
    (marks (P := P) (J := J) (c := c) (fun _ => 1) (fun _ : Unit => s) (fun _ : Unit => s)) N).old pk γ G).dir

def resp (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (s : Slope b ε hor d) (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (G : ML (pmC d J P hor)) : ℝ :=
  (raw b ε P hor d J c R₀ N s pk γ G).2 () 0

variable (r) in
theorem leg_imag (hD : D.Good) (i : Fin 4) (hs : Carries ρ τ e' Complex.I s) (pk) (γ : HB d J) (G) :
    singletonCF i (.inr e') (fibre (Interface.potN b ε P hor d J c R₀ r ρ τ N) pk γ G) =
      Complex.I * (resp b ε P hor d J c R₀ N s pk γ G : ℂ) :=
  ((stage_fits (k := ⟨i,.inr e',.inr (),0⟩)
    (carries_in (r := r) (P := P) rfl hs (law P J (fun _ => 1) (fun _ : Unit => s) (fun _ : Unit => s))
      (fun _ _ _ _ => by simp [Pick.value, law]))
    (carries_out (r := r) (P := P) (J := J) (c := c) hD rfl hs (marks (P := P) (J := J) (c := c) (fun _ => 1) (fun _ : Unit => s) (fun _ : Unit => s))
      (fun _ _ _ _ _ => by simp [Pick.value, marks])) c R₀ N).1.fibre pk γ G).leg

variable (r) in
theorem leg_real (hD : D.Good) (i : Fin 4) (hs : Carries ρ τ e' 1 s) (pk) (γ : HB d J) (G) :
    singletonCF i (.inr e') (fibre (Interface.potN b ε P hor d J c R₀ r ρ τ N) pk γ G) =
      ((raw b ε P hor d J c R₀ N s pk γ G).1 () 0 : ℂ) :=
  ((stage_fits (k := ⟨i,.inr e',.inl (),0⟩)
    (carries_in (r := r) (P := P) rfl hs (law P J (fun _ => 1) (fun _ : Unit => s) (fun _ : Unit => s))
      (fun _ _ _ _ => by simp [Pick.value, law]))
    (carries_out (r := r) (P := P) (J := J) (c := c) hD rfl hs (marks (P := P) (J := J) (c := c) (fun _ => 1) (fun _ : Unit => s) (fun _ : Unit => s))
      (fun _ _ _ _ _ => by simp [Pick.value, marks])) c R₀ N).1.fibre pk γ G).leg

/-- no density probes -/
def noRead (J : ℕ) : Readout J Empty := ⟨fun t => t.elim, fun t => t.elim, fun t => t.elim, fun t => t.elim⟩

/-! ### linear relations between probes -/

def step (u : ℝ) : ℝ := if u < 1 then 0 else 1
def late (u : ℝ) : Bool := decide (¬ u < 1)

def Slope.zero : Slope b ε hor d := ⟨fun _ _ => 0, fun _ _ => 0⟩
def Slope.neg (s : Slope b ε hor d) : Slope b ε hor d := ⟨fun u a => -s.o u a, fun u v => -s.w u v⟩

theorem zero_resp (hD : D.Good) (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J)
    (G : ML (pmC d J P hor)) :
    (raw b ε P hor d J c R₀ N (Slope.zero : Slope b ε hor d) pk γ G).1 () 0 = 0 ∧
      resp b ε P hor d J c R₀ N (Slope.zero : Slope b ε hor d) pk γ G = 0 := by
  have h1 : Carries (b := b) (ε := ε) (hor := hor) (d := d) (fun _ _ (_ : Unit) => 0) (fun _ _ _ => 0) () 1 Slope.zero :=
    ⟨fun _ _ => by simp [Slope.zero], fun _ _ => by simp [Slope.zero]⟩
  have h2 : Carries (b := b) (ε := ε) (hor := hor) (d := d) (fun _ _ (_ : Unit) => 0) (fun _ _ _ => 0) () Complex.I Slope.zero :=
    ⟨fun _ _ => by simp [Slope.zero], fun _ _ => by simp [Slope.zero]⟩
  have e := (leg_real (P := P) (c := c) (R₀ := R₀) (N := N) (noRead J) hD 0 h1 pk γ G).symm.trans (leg_imag (noRead J) hD 0 h2 pk γ G)
  have r := congrArg Complex.re e
  have i := congrArg Complex.im e
  simp at r i
  exact ⟨r, i.symm⟩

/-- the two ends of the auxiliary graph: s and -s -/
def ends (s : Slope b ε hor d) : Bool → Slope b ε hor d := fun x => if x then s else s.neg

variable [Fintype E]

/-- probe labels: (switch, channel) -/
abbrev Lab (E : Type) := Bool × (Bool ⊕ E)

def sl (s : Slope b ε hor d) (Y : E → Slope b ε hor d) : Lab E → Slope b ε hor d :=
  fun x => if x.1 then Sum.elim (ends s) Y x.2 else Slope.zero

def ph : Lab E → ℂ := fun x => Sum.elim (fun _ => 1) (fun _ => Complex.I) x.2

def relO (s : Slope b ε hor d) (Y : E → Slope b ε hor d) : ℝ → Ac d → Lab E → ℂ :=
  fun u a x => ph x * ((sl s Y x).o u a : ℂ)
def relV (s : Slope b ε hor d) (Y : E → Slope b ε hor d) : ℝ → (Ysy b ε hor d).V → Lab E → ℂ :=
  fun u v x => C86Z.Physical.factor b ε hor d 0 v * (ph x * ((sl s Y x).w u v : ℂ))

omit [Fintype E] in
theorem rel_carries (s : Slope b ε hor d) (Y : E → Slope b ε hor d) (x : Lab E) :
    Carries (relO s Y) (relV s Y) x (ph x) (sl s Y x) := ⟨fun _ _ => rfl, fun _ _ => rfl⟩

/-- The integrability used for one linear relation: group A of H.13 (modules W13_*, W13L_*)'s `Moments` for
the finite family (relO, relV), with no density probe. -/
def RelMoments (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J] (c : Cst) (R₀ : ℝ) (N : ℕ)
    (s : Slope b ε hor d) (Y : E → Slope b ε hor d) : Prop :=
  Interface.Moments b ε P hor d J c R₀ (noRead J) (relO s Y) (relV s Y) N

/-- s is the sum of the slopes Y -/
structure Splits (s : Slope b ε hor d) (Y : E → Slope b ε hor d) : Prop where
  ord : ∀ u a, s.o u (.inl a) = ∑ e, (Y e).o u (.inl a)
  ver : ∀ u v, s.w u v = ∑ e, (Y e).w u v

section rel
variable {s : Slope b ε hor d} {Y : E → Slope b ε hor d}

theorem Splits.evIn (h : Splits s Y) (Q : CbB d J) (γ : HB d J) :
    evIn Q γ s = ∑ e, evIn Q γ (Y e) := by
  unfold C86Q.evIn
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · generalize γ.1.1.2.2 j = a
    cases a with
    | inl a => exact h.ord _ _
    | inr a => simp [ordv]
  · simp

theorem Splits.evOut (h : Splits s Y) (a : ((C86Z.Physical.init b ε P hor d J c.κ)).ι) (θ : (((C86Z.Physical.init b ε P hor d J c.κ)).lab a).Θ₀) :
    evOut (P := P) (J := J) (c := c) a θ s = ∑ e, evOut (P := P) (J := J) (c := c) a θ (Y e) := by
  unfold C86Q.evOut
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => h.ver _ _

theorem neg_in (Q : CbB d J) (γ : HB d J) : evIn Q γ s.neg = -evIn Q γ s := by
  unfold evIn
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · generalize γ.1.1.2.2 j = a
    cases a <;> simp [ordv, Slope.neg]
  · simp

theorem neg_out (a : ((C86Z.Physical.init b ε P hor d J c.κ)).ι) (θ : (((C86Z.Physical.init b ε P hor d J c.κ)).lab a).Θ₀) :
    evOut (P := P) (J := J) (c := c) a θ s.neg = -evOut (P := P) (J := J) (c := c) a θ s := by
  unfold evOut Slope.neg
  exact Finset.sum_neg_distrib _

theorem zero_in (Q : CbB d J) (γ : HB d J) : evIn Q γ (Slope.zero : Slope b ε hor d) = 0 := by
  unfold evIn
  refine Finset.sum_eq_zero fun j _ => ?_
  split
  · generalize γ.1.1.2.2 j = a
    cases a <;> simp [ordv, Slope.zero]
  · rfl

theorem zero_out (a : ((C86Z.Physical.init b ε P hor d J c.κ)).ι) (θ : (((C86Z.Physical.init b ε P hor d J c.κ)).lab a).Θ₀) :
    evOut (P := P) (J := J) (c := c) a θ (Slope.zero : Slope b ε hor d) = 0 := by
  simp [evOut, Slope.zero]

def src : E → Bool := fun _ => false
def dst : E → Bool := fun _ => true

/-- a flow from false to true which arrives and leaves entirely -/
theorem balance (h : ℝ → ℝ) (x : ℝ) (y : E → ℝ) (e : x = ∑ i, y i) (g : Bool → ℝ) (u v : ℝ) :
    C86P.defect (src (E := E)) dst ((fun a t => h t * (if a then x else -x), fun i t => h t * y i) : Kernels Bool E) g u v = 0 := by
  have h1 : ∑ i, (g true - g false) * (h v * y i - h u * y i) = (g true - g false) * ((h v - h u) * x) := by
    rw [e, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [C86P.defect, src, dst, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false]
  rw [h1]; ring

theorem law_balance (h : ℝ → ℝ) (hs : Splits s Y) (Q e γ G) (g : Bool → ℝ) (u v : ℝ) :
    C86P.defect (src (E := E)) dst ((law P J h (ends s) Y).proxy Q e γ G) g u v = 0 := by
  have := balance h (evIn Q γ s) (fun i => evIn Q γ (Y i)) (hs.evIn Q γ) g u v
  refine Eq.trans ?_ this
  congr 1
  refine Prod.ext (funext fun a => funext fun t => ?_) rfl
  cases a <;> simp [law, ends, neg_in]

theorem marks_balance (h : ℝ → ℝ) (hs : Splits s Y) (a γ G θ t) (g : Bool → ℝ) (u v : ℝ) :
    C86P.defect (src (E := E)) dst (marks (P := P) (J := J) (c := c) h (ends s) Y a γ G θ t) g u v = 0 := by
  have := balance h (evOut (P := P) (J := J) (c := c) a θ s) (fun i => evOut (P := P) (J := J) (c := c) a θ (Y i)) (hs.evOut a θ) g u v
  refine Eq.trans ?_ this
  congr 1
  refine Prod.ext (funext fun a => funext fun t => ?_) rfl
  cases a <;> simp [marks, ends, neg_out]

theorem step_late (u : ℝ) : step u = if late u then 1 else 0 := by
  by_cases h : u < 1 <;> simp [step, late, h]

variable (s Y) in
def rpick (i : Fin 4) (u : ℝ) (x : Bool ⊕ E) : Pick (C86Z.Coord Empty (Pl d) (Lab E)) Bool E :=
  ⟨i, .inr (late u,x), x, u⟩

theorem r_in (i : Fin 4) (u : ℝ) (x : Bool ⊕ E) :
    InputFits (rpick i u x) (C86Z.Physical.inside P hor d J (noRead J) (relO s Y) 0) (law P J step (ends s) Y) := by
  refine carries_in rfl (rel_carries s Y _) _ fun Q e γ G => ?_
  cases x <;> cases h : late u <;>
    simp [Pick.value, law, step_late, h, rpick, ph, sl, zero_in]

theorem r_out (hD : D.Good) (i : Fin 4) (u : ℝ) (x : Bool ⊕ E) :
    StartFits (rpick i u x) (C86Z.Physical.primaryJ b ε P hor d J c.κ (noRead J) (relV s Y) 0) (marks (P := P) (J := J) (c := c) step (ends s) Y) := by
  refine carries_out hD rfl (rel_carries s Y _) _ fun a γ G θ t => ?_
  cases x <;> cases h : late u <;>
    simp [Pick.value, marks, step_late, h, rpick, ph, sl, zero_out]

theorem rel_through (hD : D.Good) (hs : Splits s Y) (hr : Cube.Regular c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N) (hl : Lists c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N)
    (hm : RelMoments b ε P hor d J c R₀ N s Y) :
    Cube.Through c R₀ (law P J step (ends s) Y) (marks (P := P) (J := J) (c := c) step (ends s) Y) (src (E := E)) dst N := by
  intro j hj
  obtain ⟨hjF,hjU⟩ := Cube.stage_finite (C86P.Physical.finiteStart b ε P hor d J c.κ) c R₀ j
  have h0 : (Cube.run c R₀ (law P J step (ends s) Y) (marks (P := P) (J := J) (c := c) step (ends s) Y) 0).Marked
      (src (E := E)) dst (fun _ => 0) := by
    intro a ω G θ t _ _ g u v _ _ _
    refine (marks_balance step hs a ω G θ t g u v).trans ?_
    simp
  have hmk := Cube.run_marked c R₀ (law P J step (ends s) Y) _ h0 (J := j)
    (fun i hi => (hr i (hi.trans hj)).contained)
  have hsm := Cube.samples_of_moments (H := law P J step (ends s) Y) (Z := marks (P := P) (J := J) (c := c) step (ends s) Y)
    (fun u x => rpick 0 u x) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun u x => r_in 0 u x) (fun u x => r_out hD 0 u x) hl hm
  have hag := (Cube.run_agrees c R₀ (law P J step (ends s) Y) (marks (P := P) (J := J) (c := c) step (ends s) Y)
    (C86P.Physical.unit P hor d J) (C86P.Physical.realStart b ε P hor d J c.κ hD) j).1
  haveI : Finite (Vpot (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) j).1 (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) j).2 (c.Rj R₀ j) (2^j) j).ι := hjF.elig _
  refine ⟨(hr j hj).prob, fun i he => ⟨(hsm j hj i he).gain, ?_⟩, fun _ _ _ => First.summableAt_finite _⟩
  filter_upwards [(hsm j hj i he).ae, (hr j hj).den i he, (hr j hj).deep i he] with q htq hnq hdq
  intro ω G hx l hl'
  have hi := htq ω G hx l hl'
  refine ⟨Cube.den_ne_zero _ (C86P.Physical.unit P hor d J) hag (hnq ω G hx l hl'), hi.den,
    Eventually.of_forall fun _ => First.summableAt_finite _,
    Eventually.of_forall fun ω' g u v _ _ _ => law_balance step hs _ _ _ _ g u v, hi.aux, hi.num,
    Eventually.of_forall fun _ => Eventually.of_forall fun _ => First.summableAt_finite _, ?_⟩
  refine Eventually.of_forall fun θ => ?_
  have hg : ∀ z ∈ (((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) j).2.lab i).marks θ.1 : Finset (MkB d J)), 0 < dep (q.2 l).1 z.cell :=
    fun z hz => hdq l _ ((hr j hj).contained i θ.1 z hz)
  filter_upwards [C86B.on_kernel P hg ((pmC d J P hor).ext (q.2 l) ω G)] with ω' hlive
  intro hn g u v hu huv hv
  dsimp only [Cube.integrand] at hn
  rw [First.base_mul, First.base_mul] at hn
  have hb := (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hn).1).2
  have him : Cube.InternalMarks (pmC d J P hor) (((stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) j).2.lab i).marks θ.1) :=
    fun z hz => not_not_intro (hlive.source z hz)
  rw [C86P.defect_add, law_balance step hs, hmk i _ _ _ _ hb him g u v hu huv hv]
  simp [law]

/-- **Linearity in the slope.** The real response to s is the sum of the
imaginary responses to its parts. -/
theorem resp_split (hD : D.Good) (hs : Splits s Y) (hr : Cube.Regular c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N)
    (hl : Lists c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N) (hm : RelMoments b ε P hor d J c R₀ N s Y)
    (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (G : ML (pmC d J P hor)) :
    (raw b ε P hor d J c R₀ N s pk γ G).1 () 0 = ∑ e, resp b ε P hor d J c R₀ N (Y e) pk γ G := by
  haveI := (Cube.stage_finite (C86P.Physical.finiteStart b ε P hor d J c.κ) c R₀ N).2
  have hn := neutral_iff.mp (fibre_neutral (Cube.run_good c R₀ _ _ (src (E := E)) dst
    (rel_through hD hs hr hl hm)).1 pk γ G) (fun x => if x then 1 else 0) 0 1 le_rfl zero_le_one le_rfl
  set K := (realFibre (Cube.run c R₀ (law P J step (ends s) Y) (marks (P := P) (J := J) (c := c) step (ends s) Y) N).old pk γ G).dir with hK
  have fit (u : ℝ) (x : Bool ⊕ E) := (stage_fits (r_in (s := s) (Y := Y) (P := P) (J := J) 0 u x)
    (r_out (P := P) (J := J) (c := c) (s := s) (Y := Y) hD 0 u x) c R₀ N).1.fibre pk γ G
  have l1 : late 1 = true := by simp [late]
  have l0 : late 0 = false := by simp [late]
  have h1 := (fit 1 (.inl true)).leg.symm.trans
    (leg_real (noRead J) hD 0 (e' := ((late 1,.inl true) : Lab E)) (rel_carries s Y _) pk γ G)
  have h2 (e : E) := (fit 1 (.inr e)).leg.symm.trans
    (leg_imag (noRead J) hD 0 (e' := ((late 1,.inr e) : Lab E)) (rel_carries s Y _) pk γ G)
  have z1 := (fit 0 (.inl true)).leg.symm.trans
    (leg_real (noRead J) hD 0 (e' := ((late 0,.inl true) : Lab E)) (rel_carries s Y _) pk γ G)
  have z2 (e : E) := (fit 0 (.inr e)).leg.symm.trans
    (leg_imag (noRead J) hD 0 (e' := ((late 0,.inr e) : Lab E)) (rel_carries s Y _) pk γ G)
  rw [show sl s Y (late 1,.inl true) = s by simp [sl, l1, ends]] at h1
  simp only [show ∀ e, sl s Y (late 1,.inr e) = Y e from fun e => by simp [sl, l1]] at h2
  rw [show sl s Y (late 0,.inl true) = Slope.zero by simp [sl, l0], (zero_resp hD pk γ G).1] at z1
  simp only [show ∀ e, sl s Y (late 0,.inr e) = Slope.zero from fun e => by simp [sl, l0], (zero_resp hD pk γ G).2] at z2
  have a1 : K.1 true 1 = (raw b ε P hor d J c R₀ N s pk γ G).1 () 0 := Complex.ofReal_injective h1
  have a0 : K.1 true 0 = 0 := Complex.ofReal_injective z1
  have b1 (e : E) : K.2 e 1 = resp b ε P hor d J c R₀ N (Y e) pk γ G :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (h2 e))
  have b0 (e : E) : K.2 e 0 = 0 := Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero (z2 e))
  change C86P.defect _ _ K _ 0 1 = 0 at hn
  simp only [C86P.defect, src, dst, Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, a1, a0, b1, b0,
    sub_zero, one_mul, zero_mul, add_zero] at hn
  exact sub_eq_zero.mp hn

/-- the two readings agree -/
theorem raw_eq (hD : D.Good) (hr : Cube.Regular c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N)
    (hl : Lists c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N) (hm : RelMoments b ε P hor d J c R₀ N s (fun _ : Unit => s))
    (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (G : ML (pmC d J P hor)) :
    (raw b ε P hor d J c R₀ N s pk γ G).1 () 0 = resp b ε P hor d J c R₀ N s pk γ G := by
  simpa using resp_split hD (Y := fun _ : Unit => s) ⟨fun _ _ => by simp, fun _ _ => by simp⟩ hr hl hm pk γ G

/-- additivity for the imaginary probes -/
theorem resp_sum (hD : D.Good) (hs : Splits s Y) (hr : Cube.Regular c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N)
    (hl : Lists c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N) (hm : RelMoments b ε P hor d J c R₀ N s Y)
    (h1 : RelMoments b ε P hor d J c R₀ N s (fun _ : Unit => s))
    (pk : (stage c R₀ (C86Z.Physical.init b ε P hor d J c.κ) N).1.ι → Prop) (γ : HB d J) (G : ML (pmC d J P hor)) :
    resp b ε P hor d J c R₀ N s pk γ G = ∑ e, resp b ε P hor d J c R₀ N (Y e) pk γ G :=
  (raw_eq hD hr hl h1 pk γ G).symm.trans (resp_split hD hs hr hl hm pk γ G)

end rel
end FH.C86Q

#print axioms FH.C86Q.leg_imag
#print axioms FH.C86Q.resp_split
#print axioms FH.C86Q.resp_sum

/-
Rate g against rate 0 on the retained histories. The rate 0 bounds are
known on the histories without free pins only. This is enough, because
the rate 0 kernel started from such a record stays there.
-/
import FH.Clip_Two_Stage
import FH.Clip_NP_General_Stage
import FH.Cycle_Stable
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.CYK
open FH.CY FH.C Classical FH.CN FH.R5
open FH.RiskH.Part (map_val int_val lint_val ae_val)
open FH.RiskH.NP.Part (Cover keep pot fam lab)
variable {M : PM} {g R B ε c₀ : ℝ} {j W : ℕ} {y : Fld}
  {U : Pot M} {F : Fam M g} {D : Domain M} {S₀ : M.Hist → Prop}

/-- good configurations which moreover lie in S₀ -/
def narrow (D : Domain M) (S₀ : M.Hist → Prop) : Domain M where
  good X ω G := D.good X ω G ∧ S₀ ω
  balanced := D.balanced
  empty := D.empty
  sub b u := ⟨D.sub b u.1,u.2⟩

theorem coupled_narrow {H : Type} [MeasurableSpace H] {a b μ : Measure H} {p q : H → Prop}
    (h : Coupled a b μ g p) (hb : ∀ᵐ x ∂b, q x) : Coupled a b μ g (fun x => p x ∧ q x) := by
  obtain ⟨f,k,mf,mk,ea,eb,t⟩ := h
  refine ⟨f,k,mf,mk,ea,eb,?_⟩
  rw [eb,ae_withDensity_iff mk] at hb
  filter_upwards [t,hb] with x u v
  exact u.imp (fun w => ⟨w.1,w.2.1,w.2.2,v (by rw [w.2.1]; exact one_ne_zero)⟩) id

theorem Stable.narrow (u : Stable D g R)
    (stay : ∀ {a Q ω}, TC M a R Q → S₀ ω → ∀ G A, ∀ᵐ z ∂M.ker 0 Q A (M.ext Q ω G), S₀ z) :
    Stable (CYK.narrow D S₀) g R := by
  refine ⟨u.nT,fun q w => u.tests q w.1,?_⟩
  intro b Q ω G A q w o a
  exact coupled_narrow (u.couple q w.1 o a) (stay q w.2 G A)

theorem Frame.narrow {δ : ℝ} (u : Frame D g δ B R ε y)
    (stay : ∀ {a Q ω}, TC M a R Q → S₀ ω → ∀ G A, ∀ᵐ z ∂M.ker 0 Q A (M.ext Q ω G), S₀ z) :
    Frame (CYK.narrow D S₀) g δ B R ε y :=
  ⟨u.large,u.R0,u.g0,u.g1,u.pay,u.small,u.scale,Stable.narrow u.stable stay,u.env⟩

theorem Side.narrow (u : Side D B R c₀ ε W j y U F) :
    Side (CYK.narrow D S₀) B R c₀ ε W j y U F :=
  ⟨u.geom,u.n,u.trial,fun a => ⟨(u.lab a).m,(u.lab a).pos,(u.lab a).inside,(u.lab a).balanced,
    (u.lab a).norm,(u.lab a).trial⟩,u.active,u.sum,u.cost,u.body,u.den,u.on,u.add,u.res⟩

theorem indicator_meas {α : Type} [MeasurableSpace α] {S T : Set α} (hS : MeasurableSet S)
    (f : α → ℂ) (h : Measurable fun x : S => f x.1) :
    Measurable (Set.indicator {x : T | x.1 ∈ S} fun x : T => f x.1) := by
  have u : Measurable (S.indicator f) := by
    refine measurable_of_restrict_of_restrict_compl hS ?_ ?_
    · convert h using 1
      funext x
      exact Set.indicator_of_mem x.2 f
    · convert (measurable_const : Measurable fun _ : ↥Sᶜ => (0:ℂ)) using 1
      funext x
      exact Set.indicator_of_notMem x.2 f
  exact u.comp measurable_subtype_coe

variable {T T₀ : Set M.Hist} {E E₀ : M.Ext → Prop} {F₀ : Fam M 0}

theorem tc_keep {a : M.Pt} {Q : M.Cb} (t : TC (keep M T) a R Q) : TC (keep M T₀) a R Q :=
  ⟨t.s1,t.s2,t.sub,t.deep⟩

/-- The estimates on the smaller space give the ones on S₀ in the larger. -/
theorem lift (cT : Cover M 0 T E) (cS : Cover M 0 T₀ E₀) (inc : T₀ ⊆ T)
    {D₁ : Domain (keep M T₀)} {D₂ : Domain (keep M T)} (bal : ∀ G, D₁.balanced G → D₂.balanced G)
    (u : Side D₁ B R c₀ ε W j y (pot T₀ U) (fam T₀ F₀)) :
    Side₀ (fun z : T => z.1 ∈ T₀) D₂ B R c₀ ε W j y (pot T U) (fam T F₀) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · intro a
    have l := u.lab a
    refine ⟨l.m,l.pos,l.inside,fun ω G θ s k h => bal _ (l.balanced ⟨ω.1,k⟩ G θ s h),?_⟩
    exact l.norm.mono fun θ h s hs ω G k => h s (fun l i => tc_keep (hs l i)) ⟨ω.1,k⟩ G
  · intro a e
    have l := u.active a e
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro n q i
      exact (l.inner q i).mono fun θ h =>
        indicator_meas cS.ms (R6.NI U (F₀.lab a) y q i θ) h
    · intro n q i ω G k
      refine (l.outer q i ((keep M T₀).ext (q.2 i) ⟨ω.1,k⟩ G)).congr (ae_of_all _ fun θ => ?_)
      exact (cS.ker_int (cS.take _ _ G k) _ _ (R6.NI U (F₀.lab a) y q i θ)).trans
        (cT.ker_int (cT.take _ _ G (inc k)) _ _ (R6.NI U (F₀.lab a) y q i θ)).symm
    · intro ω G n k
      have h := l.sum ⟨ω.1,k⟩ G n
      convert h using 1
      funext q
      exact Finset.sum_congr rfl fun i _ =>
        (cT.ratio U (F₀.lab a) y q i ω G).trans (cS.ratio U (F₀.lab a) y q i ⟨ω.1,k⟩ G).symm
    · intro n q t i ω G k o
      have h := l.slot (fun l => tc_keep (t l)) i ⟨ω.1,k⟩ G o
      change ‖GAi (pot T₀ U) (lab T₀ (F₀.lab a)) y q i ⟨ω.1,k⟩ G‖ ≤ _ at h
      rw [cS.ratio] at h
      change ‖GAi (pot T U) (lab T (F₀.lab a)) y q i ω G‖ ≤ _
      rw [cT.ratio]; exact h
    · intro ω G k
      have h := l.ga ⟨ω.1,k⟩ G
      change ‖GA (pot T₀ U) (lab T₀ (F₀.lab a)) R y ⟨ω.1,k⟩ G‖ ≤ _ at h
      rw [cS.term] at h
      change ‖GA (pot T U) (lab T (F₀.lab a)) R y ω G‖ ≤ _
      rw [cT.term]; exact h
  · intro Q
    exact indicator_meas cS.ms (CY.body U Q y) (u.body Q)
  · intro a Q t ω G k o n m
    have h := u.den (tc_keep t) ⟨ω.1,k⟩ G o n m
    have e1 := cS.D (g:=0) (U:=U) y Q (M.ext Q ω.1 G) (cS.take _ _ G k)
    have e2 := cT.D (g:=0) (U:=U) y Q (M.ext Q ω.1 G) (cT.take _ _ G (inc k))
    exact h.trans_eq (congrArg (fun z => B * ‖z‖) (e1.trans e2.symm))
  · intro a Q t ω G k
    exact u.on (tc_keep t) ⟨ω.1,k⟩ G
  · intro a Q t ω G k
    have h := u.add (tc_keep t) ⟨ω.1,k⟩ G
    rw [cS.V] at h
    rw [cT.V]; exact h
  · intro a Q t ω G k
    have h := u.res (tc_keep t) ⟨ω.1,k⟩ G
    rw [cS.res] at h
    rw [cT.res]; exact h

theorem stays (cT : Cover M 0 T E) (cS : Cover M 0 T₀ E₀) (inc : T₀ ⊆ T)
    (Q : M.Cb) (ω : T) (h : ω.1 ∈ T₀) (G A : ML M) :
    ∀ᵐ z ∂(keep M T).ker 0 Q A ((keep M T).ext Q ω G), z.1 ∈ T₀ :=
  ae_val cT.ms (cS.ker_ae (cS.take Q ω.1 G h) Q A)

end FH.CYK
#print axioms FH.CYK.Stable.narrow
#print axioms FH.CYK.lift
#print axioms FH.CYK.stays

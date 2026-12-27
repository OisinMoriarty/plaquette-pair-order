/-
Local form of the class of Clip_Bare. If no free pin is visible in X (at rate
zero), the simple representative on X is in the class. A word witness of a
planar history without a pin in X shows none, which is the guard of prefB.
-/
import FH.Clip_Bare
import FH.Inset_Show
import FH.Rim_Trim
import FH.CY_Event
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.General
open FH.RiskH.General
open FH.R6 Classical
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]
variable {P : Params} {g : ℝ} {e : ExB d J} {Q : Box} {G : Finset (MkB d J)}
  {X : Finset (RC d J)}

/-- at rate zero no visible free pin -/
def BareOn (g : ℝ) (X : Finset (RC d J)) (ω : Hs d) : Prop :=
  g = 0 → ∀ (t : ℝ) (e : EvT d), Touch X t e → (t,.inl e) ∈ acs ω → e.1.isPin = false

def FineOn (g : ℝ) (X : Finset (RC d J)) (ω : Hs d) : Prop := On X ω ∧ BareOn g X ω

theorem Fine.on {ω : Hs d} (h : Fine g ω) (X : Finset (RC d J)) : FineOn g X ω :=
  ⟨Simple.apart h.1,fun z t e _ m => h.2 z t e m⟩

theorem BareOn.ms (g : ℝ) (X : Finset (RC d J)) : MeasurableSet {ω : Hs d | BareOn g X ω} := by
  refine hs_set fun c => ?_
  have eq : {t : Fin c.1 → ℝ | (⟨c,t⟩ : Hs d) ∈ {ω | BareOn g X ω}} =
      {t | g = 0 → ∀ (i : Fin c.1) (e : EvT d), c.2.2 i = .inl e → Touch X (t i) e →
        e.1.isPin = false} := by
    ext t
    constructor
    · exact fun h z i e hi ht => h z (t i) e ht (mem_acs'.mpr ⟨i,Prod.ext rfl hi⟩)
    · intro h z v e ht hv
      obtain ⟨i,hi⟩ := mem_acs'.mp hv
      have h5 : t i = v := (Prod.mk.inj hi).1
      exact h z i e (Prod.mk.inj hi).2 (by rw [h5]; exact ht)
  rw [eq]
  have hs (i : Fin c.1) (e : EvT d) : MeasurableSet {t : Fin c.1 → ℝ | Touch X (t i) e} :=
    (show Measurable (fun t : Fin c.1 → ℝ => t i) from measurable_pi_apply i) (Touch.ms X e)
  exact mimp _ (mall fun i => mall fun e => mimp _ (mim (hs i e) (MeasurableSet.const _)))

theorem FineOn.ms (g : ℝ) (X : Finset (RC d J)) : MeasurableSet {ω : Hs d | FineOn g X ω} :=
  mand (On.ms X) (BareOn.ms g X)

theorem FineOn.weak {η ζ : HB d J} (h : FineOn g X η.1) (ha : Weak.ag X η ζ) :
    FineOn g X ζ.1 := by
  refine ⟨On.weak h.1 ha,?_⟩
  rintro z t e ⟨u,hu,hx⟩ he
  have ht : 0 < t ∧ t < J := by
    obtain ⟨i,hi⟩ := mem_acs'.mp he
    rw [← show ζ.1.2 i = t from (Prod.mk.inj hi).1]
    exact ζ.2.tm i
  exact h.2 z t e ⟨u,hu,hx⟩ (((ha.1 u.1 t ht.1 ht.2 hx).2 _ rfl ⟨u,hu,rfl⟩).mpr he)

theorem fine_rep {ω : HB d J} (h : FineOn g X ω.1) : Fine g (Inset.rep X ω).1 := by
  refine ⟨Inset.simple h.1,fun z t e m => ?_⟩
  obtain ⟨a,b⟩ := Inset.old_free m
  exact h.2 z t e a b

/-- replacing chosen clocks creates no free action -/
theorem fine_trim {ω : HB d J} (h : Fine g ω.1) (A : Finset ℝ) : Fine g (Rim.rep A ω).1 :=
  ⟨Rim.simple h.1,h.2.of_sub fun _ _ m => (Rim.old_free m).2⟩

theorem din_bareOn {c : Lin Q J d} {ts : Fin c.1.1 → ℝ} (ht : ∀ i, inT Q J (ts i))
    (he : BareOn g X e.2.2.1) (hD : Din P g Q J (glu Q G e c ts) ≠ 0) :
    BareOn g X (glu Q G e c ts) := by
  rintro rfl t a v m
  by_contra q
  rcases mem_glu.mp m with h|h
  · exact q (he rfl t a v h)
  obtain ⟨j,hj,ha⟩ := in_Il h
  obtain ⟨i,hi⟩ := mem_acs'.mp m
  apply hD
  have hA : inA Q J (t,(.inl a : Ac d)) := by
    have hs := c.2.2 j
    rw [ha] at hs
    exact ⟨hj ▸ ht j,hs⟩
  have z : (∏ i, if inA Q J ((glu Q G e c ts).2 i,(glu Q G e c ts).1.2.2 i) then
      am P 0 ((glu Q G e c ts).1.2.2 i) else 1) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hi,if_pos hA,(Prod.mk.inj hi).2]
    exact am_pin (Bool.eq_true_of_not_eq_false q)
  unfold Din
  rw [z]
  simp [er]

theorem fineOn_ker (P : Params) (g : ℝ) (Q : Box) (G : Finset (MkB d J)) {e : ExB d J}
    (he : FineOn g X e.2.2.1) : ∀ᵐ ω ∂kerC P g Q G e, FineOn g X ω.1 := by
  refine ((on_iff P g Q G e X).mono fun _ z => z.mpr he.1).and ?_
  have mp := BareOn.ms (d:=d) g X
  apply ae_from_lint mp
  rw [ker_lint P g Q G e (H:={ω : Hs d | ¬ BareOn g X ω}.indicator 1)
    (measurable_one.indicator mp.compl)]
  split_ifs with hR
  · refine ENNReal.tsum_eq_zero.mpr fun c => ?_
    rw [setLIntegral_congr_fun (g:=fun _ => 0) (Ti_meas Q _) fun t ht => ?_]
    · simp
    · unfold Kf
      split_ifs with q
      · by_cases hD : Din P g Q J (glu Q G e c t) = 0
        · rw [hD,zero_mul]
        · rw [Set.indicator_of_notMem (not_not.mpr (din_bareOn ht.2 he.2 hD)),mul_zero]
      · rfl
  · rfl

theorem FineOn.ext {ω : Hs d} (h : FineOn g X ω) (Q : Box) (G : Finset (MkB d J)) :
    FineOn g X (extC Q ω G).2.2.1 :=
  ⟨Apart.ext h.1 Q G,fun z t e v m => h.2 z t e v ((ext_acs (e:=extC Q ω G) rfl).mp m).1⟩

variable {Z : Finset Cell} {w : History} {ω : HB d J}

theorem fineOn_show (hZ : ∀ z ∈ Z, 0 ≤ z.2 ∧ z.2 < J) (np : ¬ (g = 0 ∧ pinIn Z w))
    (hw : Shw Z w ω) (hX : hul X ⊆ Z.image fun z => (tp d z.1,PA.tj J z.2)) :
    FineOn g X ω.1 := by
  refine ⟨Inset.on_show hZ hw hX,fun z t e v m => ?_⟩
  have h := Inset.visible_free hZ hw hX v m
  by_contra q
  exact FH.CY.no_seenP (fun p => np ⟨z,p⟩) t (h.2.mp (Bool.eq_true_of_not_eq_false q))

theorem pin_shift {X : Finset Cell} {h : History} (a : Site) (i : ℤ) :
    pinIn (shiftCells a i X) (h.shift a i) → pinIn X h := by
  rintro ⟨b,hb,hp,u,hu,z,hz,e,ht⟩
  obtain ⟨b',hb',rfl⟩ := List.mem_map.mp hb
  obtain ⟨u',hu',rfl⟩ := List.mem_map.mp hu
  obtain ⟨z',hz',rfl⟩ := Finset.mem_image.mp hz
  refine ⟨b',hb',hp,u',hu',z',hz',?_,?_⟩
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only [Unit1.shift] at e1 e2
    exact Prod.ext (by omega) (by omega)
  · have h1 := ht.1; have h2 := ht.2
    push_cast at h1 h2
    exact ⟨by linarith,by linarith⟩

theorem witness_at {A : Finset Cell} (hf : fits d J A)
    (np : ¬ (g = 0 ∧ pinIn (shiftCells (sA d A) (sT J A) A) w))
    (hw : Shw (shiftCells (sA d A) (sT J A) A) w ω) (hx : hul X = img d J A) :
    ∃ ν : HB d J, Fine g ν.1 ∧ agB X ω ν :=
  ⟨Inset.rep X ω,fine_rep (fineOn_show (fun z hz => (hf.2 z hz).2) np hw
    (show hul X ⊆ img d J A from hx.le)),Inset.agree _ _⟩

theorem witness {A : Finset Cell} (hf : fits d J A) (np : ¬ (g = 0 ∧ pinIn A w))
    (hw : Shw (shiftCells (sA d A) (sT J A) A) (w.shift (sA d A) (sT J A)) ω)
    (hx : hul X = img d J A) : ∃ ν : HB d J, Fine g ν.1 ∧ agB X ω ν :=
  ⟨Inset.rep X ω,fine_rep (fineOn_show (fun z hz => (hf.2 z hz).2)
    (fun p => np ⟨p.1,pin_shift _ _ p.2⟩) hw (show hul X ⊆ img d J A from hx.le)),
    Inset.agree _ _⟩

end FH.RiskH.NP.General
#print axioms FH.RiskH.NP.General.fineOn_ker
#print axioms FH.RiskH.NP.General.witness

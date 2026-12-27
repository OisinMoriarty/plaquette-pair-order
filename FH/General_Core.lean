/-
The general position needed by the one-free-move rule. No time restrictions
on pins or on coincidences between pinned and free actions are imposed here.
-/
import FH.Weak_Loc
import FH.R6_Cut
import FH.R6_MG
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.General
open FH.R6
variable {d : ℕ} [NeZero d] {J : ℕ} [NeZero J]

def Apart (See : ℝ → EvT d → Prop) (ω : Hs d) : Prop :=
  ∀ t (e e' : EvT d), See t e → See t e' →
    (t,.inl e) ∈ acs ω → (t,.inl e') ∈ acs ω → e = e'

def Touch (X : Finset (RC d J)) (t : ℝ) (e : EvT d) : Prop :=
  ∃ u ∈ uo (.inl e : Ac d), cellR (u.1,t) ∈ X

abbrev Simple : Hs d → Prop := Apart (fun _ _ => True)
abbrev On (X : Finset (RC d J)) : Hs d → Prop := Apart (Touch X)

variable {see : ℝ → EvT d → Prop} {ω : Hs d} {X Y : Finset (RC d J)}

omit [NeZero d] in
theorem Simple.apart (h : Simple ω) : Apart see ω := fun t e e' _ _ => h t e e' trivial trivial

theorem Apart.ext (h : Apart see ω) (Q : Box) (G : Finset (MkB d J)) :
    Apart see (extC Q ω G).2.2.1 :=
  fun t e e' he he' ha ha' => h t e e' he he'
    ((ext_acs (e:=extC Q ω G) rfl).mp ha).1 ((ext_acs (e:=extC Q ω G) rfl).mp ha').1

theorem On.mono (h : On X ω) (sub : Y ⊆ X) : On Y ω := by
  rintro t e e' ⟨u,hu,hx⟩ ⟨v,hv,hy⟩
  exact h t e e' ⟨u,hu,sub hx⟩ ⟨v,hv,sub hy⟩

theorem On.weak {η ζ : HB d J} (h : On X η.1) (ha : Weak.ag X η ζ) : On X ζ.1 := by
  have transfer : ∀ t (e : EvT d), Touch X t e → (t,.inl e) ∈ acs ζ.1 →
      (t,.inl e) ∈ acs η.1 := by
    rintro t e ⟨u,hu,hx⟩ he
    have ht : 0 < t ∧ t < J := by
      obtain ⟨i,hi⟩ := mem_acs'.mp he
      rw [← show ζ.1.2 i = t from (Prod.mk.inj hi).1]
      exact ζ.2.tm i
    exact ((ha.1 u.1 t ht.1 ht.2 hx).2 _ rfl ⟨u,hu,rfl⟩).mpr he
  exact fun t e e' he he' m m' => h t e e' he he' (transfer t e he m) (transfer t e' he' m')

theorem Apart.ms (h : ∀ e, MeasurableSet {t | see t e}) :
    MeasurableSet {ω | Apart see ω} := by
  refine hs_set fun c => ?_
  have eq : {t : Fin c.1 → ℝ | (⟨c,t⟩ : Hs d) ∈ {ω | Apart see ω}} =
      {t | ∀ (i j : Fin c.1) (e e' : EvT d), c.2.2 i = .inl e →
        c.2.2 j = .inl e' → t i = t j → see (t i) e → see (t i) e' → e = e'} := by
    ext t
    constructor
    · intro hw i j e e' h1 h2 hij h3 h4
      exact hw (t i) e e' h3 h4 (mem_acs'.mpr ⟨i,Prod.ext rfl h1⟩)
        (mem_acs'.mpr ⟨j,Prod.ext hij.symm h2⟩)
    · intro ht v e e' h1 h2 h3 h4
      obtain ⟨i,h5⟩ := mem_acs'.mp h3
      obtain ⟨j,h6⟩ := mem_acs'.mp h4
      have hv : t i = v := (Prod.mk.inj h5).1
      exact ht i j e e' (Prod.mk.inj h5).2 (Prod.mk.inj h6).2 (hv.trans (Prod.mk.inj h6).1.symm)
        (hv.symm ▸ h1) (hv.symm ▸ h2)
  rw [eq]
  have hs (i : Fin c.1) (e : EvT d) : MeasurableSet {t : Fin c.1 → ℝ | see (t i) e} :=
    (show Measurable (fun t : Fin c.1 → ℝ => t i) from measurable_pi_apply i) (h e)
  exact mall fun i => mall fun j => mall fun e => mall fun e' => mimp _ (mimp _
    (mim (meq i j) (mim (hs i e) (mim (hs i e')
      (MeasurableSet.const _)))))

theorem Simple.ms : MeasurableSet {ω : Hs d | Simple ω} :=
  Apart.ms fun _ => MeasurableSet.const _

theorem Touch.ms (X : Finset (RC d J)) (e : EvT d) : MeasurableSet {t | Touch X t e} :=
  mex fun u => mand (MeasurableSet.const _) (cellR_m (J:=J) u.1 {x : RC d J | x ∈ X})

theorem On.ms (X : Finset (RC d J)) : MeasurableSet {ω | On X ω} := Apart.ms (Touch.ms X)

end FH.RiskH.General
#print axioms FH.RiskH.General.On.ms
#print axioms FH.RiskH.General.Simple.ms
#print axioms FH.RiskH.General.On.weak


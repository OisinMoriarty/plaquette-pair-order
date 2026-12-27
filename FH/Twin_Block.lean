/-
At one clock the Occ relation classifies all visible units together.
It cannot recognize both free moves, even after a recoding of every
prescribed unit. This pointwise statement does not disprove C12.
-/
import FH.Twin_Wall
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Twin
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {Q : Box}

variable (B : Patch d) (C : Clock J)
open Patch

variable {ω ψ : HB d J} {G : Finset (MkB d J)} {X : Finset Cell} {S : Finset (RC d J)}

theorem outside_same {ν ν' : Hs d} {G G' : Finset (MkB d J)}
    (e : extC Q ν G = extC Q ν' G') {a} (h : a ∈ acs ν') (ho : ¬ inA Q J a) :
    a ∈ acs ν := by
  have hm := (ext_acs (Q:=Q) (ω:=ν') (G:=G') (e:=extC Q ν' G') rfl).2 ⟨h,ho⟩
  exact ((ext_acs e).1 hm).1

theorem notin (ho : Outside Q B) (r f : Bool) : ¬ inA Q J (C.t f,B.act r f) :=
  ext_act (x:=B.p r false) (by rw [B.touch]; rfl) (fun h => ho r false h.1)

theorem retained (ho : Outside Q B) (he : extC Q ω.1 G = record B C Q)
    (r f : Bool) : (C.t f,B.act r f) ∈ acs ω.1 := by
  unfold record at he
  exact outside_same he ((acts B C).2 ⟨r,f,rfl⟩) (notin B C ho r f)

omit [NeZero J] in
theorem no_both {m : ℤ} {t : ℝ} (ht : t ∈ cellTime m) (f : Bool)
    (hx : ∀ r, (B.z r false,m) ∈ X)
    (ha : ∀ r, (t,B.act r f) ∈ acs ψ.1) (w : History) : ¬ Shw X w ψ := by
  intro hw
  have h (r : Bool) : isEv X w t (B.ev r f) :=
    ((hw _ (hx r) _ ht).2 (B.act r f) ⟨_,B.member r f false,rfl⟩).1 (ha r)
  have a := B.member false f false
  have bad : (B.p false false,source f false,target f false) ∈ uo (B.act true f) :=
    ((h true).1 _).2 (((h false).1 _).1 a)
  exact Bool.false_ne_true (B.row a bad rfl)

theorem blocks (ho : Outside Q B) (he : extC Q ω.1 G = record B C Q)
    (hx : ∀ r, (B.z r false,C.j) ∈ X)
    (hs : ∀ r, cellR (B.p r false,C.t false) ∈ S)
    (hw : Weak.ag S ω ψ) (w : History) : ¬ Shw X w ψ := by
  apply no_both B (C.inside false) false hx _ w
  intro r
  have f := hw.1 _ _ (C.bounds false).1 (C.bounds false).2 (hs r)
  exact (f.2 _ rfl ⟨_,B.member r false false,rfl⟩).1 (retained B C ho he r false)

theorem conflict (V : CbB d J) (hor : Bool) (ho : Outside V.1 B)
    (h : Screened P (FHG.Hof g) V.1.s)
    (ht : ∀ j : ℤ, η < |V.1.t0 - j| ∧ η < |V.1.t1 - j|) :
    let e := record B C V.1
    cls J (path B C) ∧ Weak.Normal (path B C) ∧
      FH.R6.CN.Realized (pmC d J P hor) V e ∧ adC P g V.1 e ∧
      rcB V.1 e = Outer.blank ∧ 1 ≤ kerC P g V.1 ∅ e Set.univ ∧
      (∀ (G : Finset (MkB d J)), (∀ v ∈ G, 0 < dep V.1 v.cell) →
        ∀ᵐ ω : HB d J ∂kerC P g V.1 G e,
          ∀ (X : Finset Cell), (∀ r, (B.z r false,C.j) ∈ X) →
          ∀ (S : Finset (RC d J)), (∀ r, cellR (B.p r false,C.t false) ∈ S) →
          ∀ ψ : HB d J, Weak.ag S ω ψ → ∀ w, ¬ Shw X w ψ) := by
  have ha := admitted B C ho h ht (le_trans zero_le_one V.2.2.1)
  refine ⟨closed B C,normalized B C,realized B C V P hor,ha,wall B C ho,mass B C V ho ha,?_⟩
  intro G hi
  filter_upwards [glueC (P:=P) (g:=g) V G ∅ (record B C V.1) hi] with ω hw
  intro X hx S hs ψ hp w
  exact blocks B C ho (hw (hist B C) rfl) hx hs hp w
end FH.RiskH.Twin
#print axioms FH.RiskH.Twin.conflict

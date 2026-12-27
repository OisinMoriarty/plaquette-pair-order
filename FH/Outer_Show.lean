/-
The contradiction is pointwise on the whole exterior fibre, and therefore
also holds almost everywhere in every interior kernel supported here.
-/
import FH.Outer_Bare
import FH.R6_Cut
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Outer
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {x : Pl d} {Q : Box}

variable {ω : HB d J} {G : Finset (MkB d J)} {V : CbB d J}

theorem read (hx : ¬ inS Q x) (he : extC Q ω.1 G = bare J x) {a : Ac d}
    (ha : ∃ v ∈ uo a, v.1 = x) (t : ℝ) :
    (t,a) ∈ acs ω.1 ↔ (t,a) ∈ [(1/3,diag x .c),(2/3,diag x .d)] := by
  have ho : ¬ inA Q J (t,a) := by
    obtain ⟨v,hv,rfl⟩ := ha
    exact fun h => hx (h.2 v hv)
  have eq := congrArg (fun e : ExB d J => acs e.2.2.1) he
  simp only [extC,bare,raw,acs_mkH'] at eq
  rw [← eq,List.mem_filter,decide_eq_true_eq,and_iff_left ho]

theorem get (hx : ¬ inS Q x) (he : extC Q ω.1 G = bare J x) :
    vl ω.1 x 0 = .e := by
  have hw := congrArg (fun e : ExB d J => e.2.2.1.1.2.1 x) he
  have hs : ¬ seam Q J x := fun e => hx e.1
  rw [vl_none (fun i hi => ((ω.2.tm i).1.not_ge hi).elim)]
  simpa only [extC,bare,raw,mkH,if_neg hs] using hw

theorem gets (hx : ¬ inS Q x) (he : extC Q ω.1 G = bare J x)
    (a : Letter) (t : ℝ) (ht : (t,diag x a) ∈ [(1/3,diag x .c),(2/3,diag x .d)]) :
    vl ω.1 x t = a := by
  have hm := (read hx he (a:=diag x a) ⟨(x,a,a),by simp [diag,uo],rfl⟩ t).2 ht
  obtain ⟨i,hi⟩ := List.mem_ofFn.1 hm
  change (ω.1.2 i,ω.1.1.2.2 i) = _ at hi
  obtain ⟨rfl,hac⟩ := Prod.mk.inj hi
  have atx : At ω.1 x i := by simp [FH.R6.At,hac,tu,diag,uo]
  rw [vl_at ω.2 atx]
  simp [outL,hac,tu,diag,uo]

theorem impossible (hx : ¬ inS Q x) (he : extC Q ω.1 G = bare J x)
    {X : Finset Cell} {z : Site} (hz : (z,0) ∈ X) (hp : tp d z = x) (h : History) :
    ¬ Shw X h ω := by
  subst x
  refine no_show hz ?_ ?_ ?_ ?_
  · intro t _ a ha v hv hve
    have ha' := (read hx he ⟨v,hv,hve⟩ t).1 ha
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at ha'
    rcases ha' with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
      simp [uo,diag] at hv <;> subst v <;> rfl
  · exact ⟨0,by norm_num [cellTime], get hx he⟩
  · exact ⟨1/3,by norm_num [cellTime],gets hx he .c _ (by simp)⟩
  · exact ⟨2/3,by norm_num [cellTime],gets hx he .d _ (by simp)⟩

theorem almost (hx : ¬ inS V.1 x) (hi : ∀ v ∈ G, 0 < dep V.1 v.cell) :
    ∀ᵐ ω : HB d J ∂kerC P g V.1 G (bare J x),
      ∀ {X : Finset Cell} {z : Site}, (z,0) ∈ X → tp d z = x → ∀ h, ¬ Shw X h ω := by
  filter_upwards [glueC (P:=P) (g:=g) V G ∅ (bare J x) hi] with ω hw
  intro X z hz hp h
  exact impossible hx (hw (hb J x) (represented hx)) hz hp h

end FH.RiskH.Outer
#print axioms FH.RiskH.Outer.impossible
#print axioms FH.RiskH.Outer.almost

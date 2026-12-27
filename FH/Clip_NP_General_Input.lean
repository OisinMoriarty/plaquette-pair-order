/-
The input assumptions of C.10 descend to the retained histories.
The structural mark predicate is unchanged, including all separation tests.
-/
import FH.Clip_NP_General_Mod
import FH.Clip_NP_General_LC
open MeasureTheory FH.C FH.PA FH.PB
open FHG (er)
open scoped ENNReal
noncomputable section
namespace FH.RiskH.NP.Part
open FH.RiskH.Part
open FH.R5 FH.R6
variable {M : PM} {g : ℝ} {S : Set M.Hist} {mG : MeasurableSpace (ML M)}
  {Ki : M.Cb → M.Hist → ℕ} {ok : Finset M.Cell → ML M → Prop}
  {agree : Finset M.Cell → M.Hist → M.Hist → Prop} {c : Cst} {C₅ R₀ : ℝ}

theorem tr (S : Set M.Hist) {x : M.Pt} {r : ℝ} {n : ℕ} {t : Tr M n} :
    TCl (M:=keep M S) x r t ↔ TCl (M:=M) x r t :=
  ⟨fun h k => ⟨(h k).s1,(h k).s2,(h k).sub,(h k).deep⟩,
    fun h k => ⟨(h k).s1,(h k).s2,(h k).sub,(h k).deep⟩⟩

theorem ok5 (S : Set M.Hist) {κ δ : ℝ} {L : Label M g}
    (a : Ok5 mG agree κ δ L) :
    Ok5 (M:=keep M S) mG (agrees M S agree) κ δ (lab S L) := by
  refine ⟨a.conn,a.m1,a.prob,a.inside,a.res,a.dis,a.A0,
    fun i => ⟨(a.tri i).1,(a.tri i).2.mono fun _ h => (tr S).mpr h⟩,?_,a.mm⟩
  obtain ⟨p,hp,hm,ha⟩ := a.gd
  refine ⟨p,hp,fun y => ?_,?_⟩
  · obtain ⟨H,hH,eH⟩ := hm y
    have mf : Measurable fun z : (S × ML M) × L.Θ => ((z.1.1.1,z.1.2),z.2) :=
      ((measurable_subtype_coe.comp (measurable_fst.comp measurable_fst)).prodMk
        (measurable_snd.comp measurable_fst)).prodMk measurable_snd
    exact ⟨_,hH.comp mf,fun θ hθ f hf ω => eH θ hθ f (fun i => (tr S).mp (hf i)) ω.1⟩
  · intro θ hθ f hf
    obtain ⟨r,c,b,d⟩ := ha θ hθ f (fun i => (tr S).mp (hf i))
    exact ⟨fun u v => r (u.1.1,u.2) (v.1.1,v.2),fun ω => c ω.1,
      fun ω => b ω.1,fun ω => d ω.1⟩

theorem in5 (S : Set M.Hist) {F : Fam M g} {l C : ℝ}
    (a : R6.In5 mG agree c l C F) :
    R6.In5 (M:=keep M S) mG (agrees M S agree) c l C (fam S F) :=
  ⟨fun i => ok5 S (a.ok i),a.flag,a.size,a.B⟩

theorem lok (S : Set M.Hist) {L : Label M g} (a : R6.CN.LokS ok L) :
    R6.CN.LokS (M:=keep M S) ok (lab S L) :=
  ⟨fun ω => a.1 ω.1,fun ω => a.2 ω.1⟩

theorem okc (S : Set M.Hist) (a : OkC (M:=M) ok) : OkC (M:=keep M S) ok := by
  exact ⟨a.empty,a.mono,a.union⟩

end FH.RiskH.NP.Part
#print axioms FH.RiskH.NP.Part.in5
#print axioms FH.RiskH.NP.Part.lok

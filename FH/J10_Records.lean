/- Every increasing list of ordinary crossings has a legal discrete
   encoding, retaining both halves. -/
import FH.J10_Mark
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.J10
open FH FH.HX.Sh FH.HX.Cu FH.HX.Cu.J9 FH.J8
local notation "er" => ENNReal.ofReal
variable {Q B : Box} {S : State} {Φ : MPot} {P : Params} {d : CoreDatum}
  {F : Finset ℕ} {dat : ℕ → CoreDatum} {G : ∀ i, Set (Fin (dat i).n → ℝ)}
  {lam : Record} {b : V3_D} {n : ℕ}

open FH.J9
variable {ℓ L : List Ev} {u w : Word} {ts : Fin n → ℝ} {ev : Fin n → FreeEvent}


def Clear (B : Box) (lam : Record) : Prop := ∀ x ∈ lam.acts, ¬ inB B x

lemma clear {r : ℝ} (hl : Unrestricted 16 Q lam)
    (g : FHGR.InB Q B r) (h : 16 < r) : Clear B lam := by
  have hi : R8.Q.Interior B Q := by
    refine ⟨?_,?_,by linarith only [g.l3,h],?_,?_,by linarith only [g.h3,h]⟩
    · exact_mod_cast (show (Q.x1:ℝ)+16 < B.x1 by linarith only [h,g.l1])
    · exact_mod_cast (show (Q.x2:ℝ)+16 < B.x2 by linarith only [h,g.l2])
    · exact_mod_cast (show (B.x1:ℝ)+B.L1+16 < Q.x1+Q.L1 by linarith only [h,g.h1])
    · exact_mod_cast (show (B.x2:ℝ)+B.L2+16 < Q.x2+Q.L2 by linarith only [h,g.h2])
  intro x hx inn
  obtain ⟨_,_,_,f,hf⟩ := hl x hx
  exact (R8.Q.inside hi inn.1 inn.2.1 inn.2.2 f).not_ge hf

lemma hv_encode {i : Fin n → Unit1} {f : Fin n → Face}
    (he : ∀ j, hv1 B (ts j,ev j) = [J10.half (ts j) (i j) (f j)]) :
    hv B (lst ts ev) = List.ofFn fun j => J10.half (ts j) (i j) (f j) := by
  let g := fun j => J10.half (ts j) (i j) (f j)
  unfold hv lst
  rw [List.ofFn_eq_map, List.ofFn_eq_map,List.flatMap_map]
  have h : (fun j => hv1 B (ts j,ev j)) = fun j => [g j] := funext he
  rw [h]
  have single : ∀ l : List (Fin n), l.flatMap (fun j => [g j]) = l.map g := by
    intro l; induction l with
    | nil => rfl
    | cons j l ih => simp only [List.flatMap_cons,List.singleton_append,List.map_cons,ih]
  exact single _

lemma records (hc : Clear B lam) (hs : Srt L)
    (h : ∀ y ∈ L, Kc B y.1 y.2 ∧ y.2.ok Q.sites)
    (hw : ∀ x ∉ B.sites, u x = .e ∧ w x = .e) :
    ∃ d : CoreDatum, d.Ok B ∧ d.n = L.length ∧ ∃ ts : Fin d.n → ℝ, StrictMono ts ∧
      L = lst ts (events d) ∧ recP B lam L u w = d.rcd ts := by
  classical
  obtain ⟨n,ts,ev,ht,rfl⟩ := srt_get L hs
  have e := (lst_forall (ts := ts) (ev := ev)
    (p := fun y => Kc B y.1 y.2 ∧ y.2.ok Q.sites)).1 h
  choose i o f leg left right using fun j => mark_one (e j).1 (e j).2
  let d := CoreDatum.mk u w n i o f
  refine ⟨d,⟨hw,leg⟩, by simp [d],ts,ht,?_,?_⟩
  · have eq : events d = ev := funext left
    rw [eq]
  · have nil : lam.acts.filter (fun a => inB B a) = [] := by
      simp only [List.filter_eq_nil_iff,decide_eq_true_eq]
      exact hc
    rw [recP,nil,List.nil_append,hv_encode (i := i) (f := f) right]
    rfl

end FH.J10
#print axioms FH.J10.records

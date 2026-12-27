/-
An exterior which is realized, admitted at every screened scale, and
has a nonzero unmarked kernel. There are no collisions, no integer
times, no nonzero sources and no free pins. Its two diagonal matrix
units disagree with their input, outside the cube only.
-/
import FH.Outer_Flat
import FH.CN_Sep
open MeasureTheory FH.C FH.PA FH.R6 FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Outer
open Classical
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {g : ℝ} {x : Pl d} {Q : Box}

open FH.R6.CN

def diag (x : Pl d) (u : Letter) : Ac d := .inr ([(x,u,u)],some 0,false)
def raw (x : Pl d) := mkH (fun _ => .e) [(1/3,diag x .c),(2/3,diag x .d)]
def bare (J : ℕ) [NeZero J] (x : Pl d) : ExB d J :=
  (fun _ => .e,fun _ => .e,raw x,∅)

theorem ordered : Can J (raw x) where
  ord := by
    intro i j hij
    change Fin 2 at i j
    change i.val < j.val at hij
    have hjl : j.val < 2 := j.isLt
    have hi : i = 0 := by omega
    have hj : j = 1 := by omega
    subst i j
    exact Prod.Lex.left _ _ (show (1:ℝ)/3 < 2/3 by norm_num)
  tm i := by
    have h : (1:ℝ) ≤ J := by exact_mod_cast NeZero.pos J
    change Fin 2 at i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · change 0 < (1:ℝ)/3 ∧ (1:ℝ)/3 < J
      constructor <;> linarith
    · change 0 < (2:ℝ)/3 ∧ (2:ℝ)/3 < J
      constructor <;> linarith
  gd i := by
    change Fin 2 at i
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact ⟨x,.c,.c,0,rfl⟩
    · exact ⟨x,.d,.d,0,rfl⟩
  dj := by
    intro i j hn ht
    change Fin 2 at i j
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl <;>
      rcases (show j = 0 ∨ j = 1 by omega) with rfl|rfl
    · exact (hn rfl).elim
    · change (1:ℝ)/3 = 2/3 at ht
      norm_num at ht
    · change (2:ℝ)/3 = 1/3 at ht
      norm_num at ht
    · exact (hn rfl).elim

def hb (J : ℕ) [NeZero J] (x : Pl d) : HB d J := ⟨raw x,ordered⟩

theorem elsewhere {y : Pl d} (hne : x ≠ y) (i : Fin (raw x).1.1) : ¬ At (raw x) y i := by
  change Fin 2 at i
  rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
  · change ¬ (tu (diag x .c) y).isSome = true
    simp [tu,uo,diag,hne]
  · change ¬ (tu (diag x .d) y).isSome = true
    simp [tu,uo,diag,hne]

omit [NeZero J] in
theorem outside (hx : ¬ inS Q x) (u : Letter) (t : ℝ) :
    ¬ inA Q J (t,diag x u) :=
  fun h => hx (h.2 (x,u,u) (by simp [diag,uo]))

theorem represented (hx : ¬ inS Q x) : extC Q (raw x) ∅ = bare J x := by
  unfold extC bare
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext y
    change (if inS Q y then _ else _) = _
    split
    · rename_i hy
      exact vl_none (fun i _ => elsewhere (show x ≠ y from fun e => hx (e.symm ▸ hy)) i)
    · rfl
  · funext y
    change (if inS Q y then _ else _) = _
    split
    · rename_i hy
      exact vm_none (fun i _ => elsewhere (show x ≠ y from fun e => hx (e.symm ▸ hy)) i)
    · rfl
  · simp [raw,acs_mkH',outside (J:=J) hx]
    simp [mkH]
  · exact Finset.filter_empty _

theorem realized (hor : Bool) {V : CbB d J} (hx : ¬ inS V.1 x) :
    Realized (pmC d J P hor) V (bare J x) := ⟨hb J x,∅,represented hx⟩

def blank : Record := ⟨fun _ => .e,fun _ => .e,[]⟩

theorem wall : rcB Q (bare J x) = blank := by
  simp [rcB,recT,bare,blank,raw,acs_mkH',diag,isMk]

theorem screened (h : Screened P (FHG.Hof g) Q.s)
    (ht : ∀ j : ℤ, η < |Q.t0 - j| ∧ η < |Q.t1 - j|) (hs : 0 ≤ Q.s) :
    Admitted P (FHG.Hof g) Q blank := by
  refine ⟨by simp [WellFormed,blank],rfl,?_,?_,?_,?_,fun h' => False.elim (h' h)⟩
  · exact ⟨⟨ht,by simp [blank]⟩,by simp [blank,Record.caps],by simp [blank,netParity],
      by simp [blank,netCount,sumDn]⟩
  · simp [test2,blank,KP,onTile,tol₀]
    positivity
  · exact ⟨⟨by simp [blank,Record.clock],capOrd_of_nocap (by simp [blank])⟩,
      by simp [blank,Record.clock]⟩
  · simp [test4,blank,Record.clock,gaps,h,tol₀]
    positivity

theorem admitted (hx : ¬ inS Q x) (h : Screened P (FHG.Hof g) Q.s)
    (ht : ∀ j : ℤ, η < |Q.t0 - j| ∧ η < |Q.t1 - j|) (hs : 0 ≤ Q.s) :
    adC P g Q (bare J x) := by
  refine ⟨?_,by simp [plB,bare],by rw [wall]; exact screened h ht hs⟩
  rw [← represented hx]
  exact Rok_ext _ (hb J x) _
end FH.RiskH.Outer
#print axioms FH.RiskH.Outer.admitted
#print axioms FH.RiskH.Outer.realized

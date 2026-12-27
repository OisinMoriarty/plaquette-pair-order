/-
Grouping ordinary moves by first site and integer time cell, and charging crowded cells by the D.9 logarithmic moment.
-/
import FH.DT_Sweep
open MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace FH.DT
open FH FH.R4 FH.HX.Cu FH.HX.Sh FH.KQ
local notation "er" => ENNReal.ofReal
open FH.K

open Classical
def tick (p : Prop) : ℝ := if p then 1 else 0
theorem tick_nn (p : Prop) : 0 ≤ tick p := by unfold tick; split <;> norm_num
theorem tick_mono {p q : Prop} (h : p → q) : tick p ≤ tick q := by
  by_cases hp : p
  · simp [tick,hp,h hp]
  · simp [tick,hp]; split <;> norm_num

def wsum (l : List TE) (f : TE → ℝ) : ℝ := (l.map f).sum
theorem wsum_mono {l : List TE} {f g : TE → ℝ} (h : ∀ e ∈ l, f e ≤ g e) :
    wsum l f ≤ wsum l g := by
  induction l with
  | nil => exact le_rfl
  | cons x xs ih => exact add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
theorem wsum_zero (l : List TE) : wsum l (fun _ => 0) = 0 := by simp [wsum]
theorem wsum_none {l : List TE} {f : TE → ℝ} (h : ∀ e ∈ l, f e = 0) : wsum l f = 0 := by
  rw [← wsum_zero l]; exact congrArg List.sum (List.map_congr_left h)
theorem wsum_add (l : List TE) (f g : TE → ℝ) :
    wsum l (fun e => f e + g e) = wsum l f + wsum l g := by
  induction l with
  | nil => simp [wsum]
  | cons x xs ih => unfold wsum at *; simp only [List.map_cons,List.sum_cons,ih]; ring
theorem wsum_idx {ι : Type} (s : Finset ι) (l : List TE) (f : ι → TE → ℝ) :
    ∑ i ∈ s, wsum l (f i) = wsum l (fun e => ∑ i ∈ s, f i e) := by
  induction l with
  | nil => simp [wsum]
  | cons x xs ih =>
    unfold wsum at *; simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]
theorem wsum_count (l : List TE) (p : TE → Prop) [DecidablePred p] :
    wsum l (fun e => tick (p e)) = ((l.filter fun e => decide (p e)).length : ℝ) := by
  induction l with
  | nil => simp [wsum]
  | cons e l ih =>
    change tick (p e)+wsum l (fun x => tick (p x)) = _
    rw [ih]
    by_cases c : p e <;> simp [tick,c,add_comm]

def src (e : TE) : Site := (e.2.units.head?.map (·.x)).getD 0
def key (e : TE) : Site × ℕ := (src e,⌊e.1⌋₊)
def moves (h : THist) (i : Site × ℕ) : ℝ := cellMoves h i.1 i.2
def hot (P : Params) (m : ℕ) (h : THist) (e : TE) : Prop := threshold P m < moves h (key e)
def vhot (P : Params) (m : ℕ) (h : THist) (e : TE) := tick (hot P m h e)


variable {m : ℕ} {P : Params} {h : THist} {e : TE}

theorem key_src (reg : RegT m (0,0) h) (he : e ∈ h.2) :
    (e.2.units.head?.map (·.x)) = some (src e) ∧ src e ∈ bxS m (0,0) := by
  obtain ⟨x,hor,a,b,a',b',f,hx,_⟩ := reg.mv e he
  refine ⟨by simp [src,f,FreeEvent.units], ?_⟩
  have s : src e = x := by simp [src,f,FreeEvent.units]
  rw [s]; exact hx

theorem key_mem (hd : b₀ ∣ m) (hm : 0 < m) (reg : RegT m (0,0) h) (he : e ∈ h.2) :
    key e ∈ (cubeBox (m/b₀)).sites ×ˢ Finset.range m := by
  rw [cube_sites hd hm]
  exact Finset.mem_product.2 ⟨(key_src reg he).2,Finset.mem_range.2
    ((Nat.floor_lt (reg.rng e he).1.le).2 (reg.rng e he).2)⟩

theorem key_moves (reg : RegT m (0,0) h) (i : Site × ℕ) :
    wsum h.2 (fun e => tick (key e = i)) = moves h i := by
  rw [wsum_count,moves,cellMoves]
  congr 2
  refine List.filter_congr fun e he => decide_eq_decide.2 ?_
  rw [(key_src reg he).1,Option.some.injEq]
  unfold key
  rw [Prod.mk.injEq]
  exact and_congr_right fun _ => Nat.floor_eq_iff (reg.rng e he).1.le


theorem hot_cell (reg : RegT m (0,0) h) (hr : Real.exp 1 ≤ threshold P m) (i : Site × ℕ) :
    wsum h.2 (fun e => if key e = i then vhot P m h e else 0) ≤
      if threshold P m < moves h i then moves h i * Real.log (moves h i) else 0 := by
  by_cases u : threshold P m < moves h i
  · have r : 1 ≤ Real.log (moves h i) := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (by positivity) (hr.trans u.le)
    rw [if_pos u]
    refine le_trans ?_ (le_mul_of_one_le_right (by unfold moves; positivity) r)
    rw [← key_moves reg i]
    refine wsum_mono fun e he => ?_
    by_cases v : key e = i <;> simp [vhot,tick,hot,v,u]
  · rw [if_neg u]
    apply le_of_eq
    exact wsum_none fun e _ => by by_cases v : key e = i <;> simp [vhot,tick,hot,v,u]

theorem hot_sum (hd : b₀ ∣ m) (hm : 0 < m) (reg : RegT m (0,0) h) (hr : Real.exp 1 ≤ threshold P m) :
    er ((h.2.map (vhot P m h)).sum) ≤ crowdX P m h := by
  let I := (cubeBox (m/b₀)).sites ×ˢ Finset.range m
  unfold crowdX
  apply ENNReal.ofReal_le_ofReal
  have a := Finset.sum_le_sum (s := I) (fun i _ => hot_cell reg hr i)
  refine le_trans ?_ (a.trans_eq ?_)
  · rw [wsum_idx]
    refine le_of_eq (congrArg List.sum (List.map_congr_left fun e he => ?_))
    exact (Finset.sum_ite_eq I (key e) (fun _ => vhot P m h e) |>.trans (if_pos (key_mem hd hm reg he))).symm
  · unfold I moves
    rw [Finset.sum_product]

/-- Each bin consists of at most one ordinary unit cell. A cut tile may meet several bins. -/
theorem bin_le {ι : Type} (reg : RegT m (0,0) h) (thr : 0 ≤ threshold P m)
    (hits : TE → Prop) (bin : TE → ι) (i : ι)
    (inj : ∀ e ∈ h.2, hits e → bin e = i → ∀ f ∈ h.2, hits f → bin f = i → key f = key e) :
    wsum h.2 (fun e => tick (hits e ∧ ¬ hot P m h e ∧ bin e = i)) ≤ threshold P m := by
  by_cases he : ∃ e ∈ h.2, hits e ∧ ¬ hot P m h e ∧ bin e = i
  · obtain ⟨e,em,et,en,eb⟩ := he
    refine le_trans ?_ (show moves h (key e) ≤ threshold P m from not_lt.1 en)
    rw [← key_moves reg]
    exact wsum_mono fun f fm => tick_mono (fun p => inj e em et eb f fm p.1 p.2.2)
  · refine le_trans (le_of_eq (wsum_none ?_)) thr
    exact fun e em => if_neg (fun eb => he ⟨e,em,eb⟩)

theorem cool_sum {ι : Type} (reg : RegT m (0,0) h) (thr : 0 ≤ threshold P m)
    (hits : TE → Prop) (bin : TE → ι) (I : Finset ι) (cover : ∀ e ∈ h.2, hits e → bin e ∈ I)
    (inj : ∀ e ∈ h.2, hits e → ∀ f ∈ h.2, hits f → bin e = bin f → key f = key e) :
    wsum h.2 (fun e => tick (hits e ∧ ¬ hot P m h e)) ≤ I.card * threshold P m := by
  have u := Finset.sum_le_sum (s := I) fun i _ => bin_le reg thr hits bin i
    (fun e em et eb f fm ft fb => inj e em et f fm ft (eb.trans fb.symm))
  rw [wsum_idx,Finset.sum_const,nsmul_eq_mul] at u
  refine (wsum_mono ?_).trans u
  intro e em
  have v : ∀ i ∈ I, 0 ≤ tick (hits e ∧ ¬ hot P m h e ∧ bin e = i) := fun i _ => tick_nn _
  by_cases c : hits e
  · exact le_trans (tick_mono (fun a => ⟨a.1,a.2,rfl⟩)) (Finset.single_le_sum v (cover e em c))
  · simp only [tick,c,false_and,if_false,Finset.sum_const_zero,le_refl]

end FH.DT
#print axioms FH.DT.hot_sum
#print axioms FH.DT.cool_sum


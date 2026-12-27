/-
Dyadic row decomposition for D.9. Measure an arbitrary initial or final segment of a spatial tile.
-/
import FH.DT_Test7
import FH.Fin_Tiles
import FH.DT_Levels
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

namespace Rows
open Classical
variable {P : Params} {Q : Box} {lam : Record} {T : Tile} {m j n : ℕ} {r H C : ℝ} {hm : 0 < m}
  {y : Site × ℝ} {h : THist} {p : ℝ → Bool} {θ : ℝ}

def sub (T : Tile) (i k : ℕ) : Tile := ⟨T.f,T.j+1,2*T.k1+i,2*T.k2+k⟩
def split4 (g : Tile → ℝ) (T : Tile) :=
  g (sub T 0 0) + g (sub T 1 0) + (g (sub T 0 1) + g (sub T 1 1))

theorem split4_add (f g : Tile → ℝ) (T : Tile) :
    split4 (fun t => f t + g t) T = split4 f T + split4 g T := by unfold split4; ring

theorem split4_nn {g : Tile → ℝ} (hg : ∀ T, 0 ≤ g T) (T : Tile) : 0 ≤ split4 g T :=
  add_nonneg (add_nonneg (hg _) (hg _)) (add_nonneg (hg _) (hg _))

theorem split4_sum (j : ℕ) (g : Tile → ℝ) :
    ∑ T ∈ tilesAt j, split4 g T = ∑ T ∈ tilesAt (j+1), g T := by
  have ex (i : ℕ) (z : Tile → ℝ) : ∑ T ∈ tilesAt i, z T =
      ∑ f : Face, ∑ a ∈ Finset.range (2^i), ∑ b ∈ Finset.range (2^i), z ⟨f,i,a,b⟩ := by
    rw [FH.Fin.sum_tilesAt]; simp only [Finset.sum_product]
  have two (M : ℕ) (z : ℕ → ℝ) :
      ∑ i ∈ Finset.range (2*M), z i = ∑ i ∈ Finset.range M, (z (2*i) + z (2*i+1)) := by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [show 2*(M+1)=2*M+1+1 by ring,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]
      ring
  rw [ex,ex]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [pow_succ,mul_comm,two]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [two,two,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [split4,sub,Nat.add_zero]
  ring

theorem width_sub (Q : Box) (T : Tile) (i k : ℕ) :
    (sub T i k).width Q = T.width Q / 2 := by
  rw [Tile.width,Tile.width,sub]
  simp only [pow_succ]
  field_simp

def seg (Q : Box) (lam : Record) (p : ℝ → Bool) (T : Tile) : ℝ :=
  sumDn ((onTile Q lam T).filter fun a => p a.t)

theorem seg_cast (Q : Box) (lam : Record) (p : ℝ → Bool) (T : Tile) :
    seg Q lam p T =
      ((FH.Fin.onSum Q lam (fun a => if p a.t then a.u.dn else 0) T : ℤ) : ℝ) := by
  unfold seg sumDn FH.Fin.onSum
  suffices g : ∀ l : List Action, ((l.filter fun a => p a.t).map (fun a => a.u.dn)).sum =
      (l.map (fun a => if p a.t then a.u.dn else 0)).sum by rw [g]
  intro l
  induction l with
  | nil => rfl
  | cons a l ih => cases e : p a.t <;> simp [e,ih]

theorem seg_split (hQ : Q.OnLattice) (lam : Record) (p : ℝ → Bool) (T : Tile) :
    seg Q lam p T = split4 (seg Q lam p) T := by
  obtain ⟨f,j,x,y⟩ := T
  simp only [split4,seg_cast]
  rw [FH.Fin.onSum_kids hQ lam _ f j (x,y)]
  rw [Fin.sum_univ_four]
  push_cast
  simp [sub,FH.Fin.kid]
  ring

def TrueTimes (lam : Record) : Prop := ∀ a ∈ lam.acts, a.foot.2 = a.t
theorem true_times (m : ℕ) (y : Site × ℝ) (h : THist) : TrueTimes (cutRec m y h) := by
  intro a ha
  obtain ⟨l,h1,h2⟩ := List.mem_flatten.1 ha
  obtain ⟨⟨t,e⟩,_,h3⟩ := List.mem_map.1 h1
  subst l
  cases e with
  | pin => simp [cutActs] at h2
  | move x hor a b a' b' =>
    unfold cutActs at h2
    dsimp only at h2
    split_ifs at h2 <;> simp at h2
    all_goals rcases h2 with rfl|rfl <;> rfl

def Split (p : ℝ → Bool) (θ : ℝ) : Prop :=
  (∃ b, ∀ t < θ, p t = b) ∧ (∃ b, ∀ t ≥ θ, p t = b)

def Flat (Q : Box) (lam : Record) (p : ℝ → Bool) (T : Tile) : Prop :=
  ∃ b, ∀ a ∈ onTile Q lam T, p a.t = b
def mid (Q : Box) (T : Tile) := tplane Q (T.j+1) (2*T.k2+1)


theorem seg_time (ht : TrueTimes lam) (hf : T.f.temporal = false)
    {a : Action} (ha : a ∈ onTile Q lam T) :
    a.t ∈ ivlt Q T.j T.k2 := by
  obtain ⟨h1,h2⟩ := List.mem_filter.1 ha
  have q := (of_decide_eq_true h2).2
  rw [← ht a h1]
  cases f : T.f <;> simp [f,Face.temporal] at hf
  all_goals rw [Tile.region,f] at q; exact q.2

theorem flat_sub (Q : Box) (ht : TrueTimes lam) (hf : T.f.temporal = false)
    (hp : Split p θ) :
    (∀ i, Flat Q lam p (sub T i 0)) ∨ (∀ i, Flat Q lam p (sub T i 1)) := by
  rcases le_total (mid Q T) θ with a|a
  · obtain ⟨b,hb⟩ := hp.1
    exact Or.inl fun i => ⟨b,fun x hx => hb _ ((seg_time ht (T := sub T i 0) hf hx).2.trans_le a)⟩
  · obtain ⟨b,hb⟩ := hp.2
    exact Or.inr fun i => ⟨b,fun x hx => hb _ (a.trans (seg_time ht (T := sub T i 1) hf hx).1)⟩

theorem flat_le (P : Params) (hf : T.f.temporal = false) (h : Flat Q lam p T) :
    |seg Q lam p T| ≤ |flux P Q lam T| := by
  obtain ⟨b,hb⟩ := h
  unfold seg
  cases b
  · rw [List.filter_eq_nil_iff.2 (fun a ha => by simp [hb _ ha])]
    simp [sumDn]
  · rw [List.filter_eq_self.2 hb]
    cases f : T.f <;> simp [f,Face.temporal] at hf
    all_goals rw [flux,f]; simp

theorem seg_le (Q : Box) (lam : Record) (p : ℝ → Bool) (T : Tile) :
    |seg Q lam p T| ≤ 2*(KP Q lam T:ℝ) := by
  have l : ∀ L : List Action, |(sumDn L:ℝ)| ≤ 2*L.length := by
    intro L
    induction L with
    | nil => simp [sumDn]
    | cons a L ih =>
      have h1 : |a.u.dn| ≤ (2:ℤ) := by
        obtain ⟨_,⟨_,x,y⟩,_,_,_⟩ := a
        cases x <;> cases y <;> norm_num [Unit1.dn,Letter.n]
      have h2 : |(a.u.dn:ℝ)| ≤ 2 := by exact_mod_cast h1
      rw [show sumDn (a::L) = a.u.dn + sumDn L from rfl,List.length_cons,Int.cast_add]
      push_cast
      exact (abs_add_le _ _).trans (by linarith)
  refine (l _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  exact_mod_cast List.length_filter_le _ _

end Rows
end FH.DT
#print axioms FH.DT.Rows.seg_split
#print axioms FH.DT.Rows.flat_sub
#print axioms FH.DT.Rows.seg_le

/-
An elementary regular record has few actions. Both time ends are uniformly separated from every prescribed action, without assuming spacing between actions at different sites.
-/
import FH.M8_Geo
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.M8
open FH FH.R7
local notation "er" => ENNReal.ofReal
set_option maxHeartbeats 850000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
variable {P : Params} {Q : Box} {lam : Record} {R : Finset Site} {D : ℕ}

open FH.QG FH.Fin FH.T8
variable {Pal : Palette} {c : DConst} {a : Face → ℝ}

def root (f : Face) : Tile := ⟨f,0,0,0⟩

theorem root_mem (h : Size P Q) (f : Face) : root f ∈ tilesAt (lastLevel P.B Q.s) := by
  rw [h.last];exact mem_tilesAt_D.mpr ⟨rfl,by simp [root],by simp [root]⟩

theorem root_list (reg : Regular Pal P Q lam a) (f : Face) :
    onTile Q lam (root f) = lam.acts.filter fun b => decide (b.f = f) := by
  have ha : lam.added = [] := List.filter_eq_nil_iff.mpr fun b hb => by simp [reg.half b hb]
  exact onTile_top reg.wf ha f

theorem no_ends (reg : Regular Pal P Q lam a) {f : Face} (hf : f.temporal = true) :
    onTile Q lam (root f) = [] := by
  rw [root_list reg]
  refine List.filter_eq_nil_iff.mpr fun b hb => ?_
  have ht := ((reg.wf b hb).2.2.2.1 (reg.half b hb)).1
  have ne : b.f ≠ f := fun e => by rw [e,hf] at ht; cases ht
  simp [ne]

theorem one_face (h : Size P Q) (reg : Regular Pal P Q lam a)
    (ha : ∀ f, |a f| ≤ 1 / 512) (f : Face) :
    ((onTile Q lam (root f)).length : ℝ) ≤ 1 / 512 * Q.s ^ 2 + 6 := by
  by_cases hf : f.temporal = true
  · rw [no_ends reg hf,List.length_nil,Nat.cast_zero]; positivity
  have hf : f.temporal = false := Bool.eq_false_iff.mpr hf
  obtain ⟨⟨F,π,so,hp⟩,-⟩ := (reg.face f).lat hf _ (root_mem h f) rfl
  have l := hp.length_eq; rw [List.length_map] at l
  have l2 := port_len F π so
  have s : sumDn (onTile Q lam (root f)) = -F := by
    rw [← port_dn F π so, ← (hp.map dnL).sum_eq, List.map_map]; rfl
  have fl := (reg.face f).r1 (root f) (top_all P.B f) rfl
  have wid : (root f).width Q = Q.s := by simp [Tile.width,root]
  rw [flux_lat P Q lam (T := root f) hf,s,wid] at fl
  have b : |(F : ℝ)| ≤ |a f| * Q.s ^ 2 + 4 := by
    have z := abs_add_le (-((-F : ℤ) : ℝ) - a f * Q.s ^ 2) (a f * Q.s ^ 2)
    rw [sub_add_cancel,abs_mul,abs_of_nonneg (sq_nonneg Q.s)] at z
    push_cast at z fl;rw [neg_neg] at z fl;linarith
  have n : ((F.natAbs : ℕ) : ℝ) = |(F:ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  rw [l]
  have : (((portLetters F π so).length : ℕ) : ℝ) ≤ F.natAbs + 2 := by exact_mod_cast l2
  linarith [mul_le_mul_of_nonneg_right (ha f) (sq_nonneg Q.s)]

theorem count_faces (l : List Action) :
    (∑ f : Face, (l.filter fun a => decide (a.f = f)).length) = l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have eq : ∀ f : Face, ((b :: l).filter fun a => decide (a.f = f)).length =
        (if b.f = f then 1 else 0) + (l.filter fun a => decide (a.f = f)).length := by
      intro f;by_cases h : b.f = f <;> simp [h,add_comm]
    simp only [eq,Finset.sum_add_distrib,ih]
    simp [add_comm]

theorem few (h : Size P Q) (reg : Regular Pal P Q lam a) (ha : ∀ f, |a f| ≤ 1 / 512) :
    16 * lam.acts.length ≤ Q.sites.card := by
  have z := Finset.sum_le_sum fun f (_ : f ∈ (Finset.univ : Finset Face)) => one_face h reg ha f
  simp_rw [root_list reg] at z
  rw [←Nat.cast_sum,count_faces,Finset.sum_const,Finset.card_univ,show Fintype.card Face = 6 by decide,nsmul_eq_mul] at z
  push_cast at z
  have q : 16 * (lam.acts.length : ℝ) ≤ Q.sites.card := by nlinarith [h.low,h.side]
  exact_mod_cast q

theorem timing (h : Size P Q) (reg : Regular Pal P Q lam a) (fit : Pal.Fits P.B) :
    Q.t0 + Pal.gap ≤ Q.t1 ∧ ∀ b ∈ lam.acts, Q.t0 + Pal.gap ≤ b.t ∧ b.t + Pal.gap ≤ Q.t1 := by
  have fit' : Pal.lo Pal.N ≤ Q.len := le_trans fit h.fit
  unfold Box.t1
  refine ⟨by linarith [lo_ge Pal Pal.N], fun b hb => ?_⟩
  have ht := ((reg.wf b hb).2.2.2.1 (reg.half b hb)).1
  have mem : b ∈ onTile Q lam (root b.f) := by rw [root_list reg]; simp [hb]
  obtain ⟨k,hk,k1,k2⟩ := ((reg.face b.f).lat ht _ (root_mem h b.f) rfl).2 b mem
  simp [root,tplane] at k1 k2
  constructor <;> linarith [lo_ge Pal k,lo_mono Pal hk]

end FH.M8

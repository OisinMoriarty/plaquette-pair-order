/-
Opening the torus and cutting a general family of boxes with individually chosen tilt vectors. This pointwise estimate has no regularity assumptions on the assignment of fields to boxes.
-/
import FH.DT_Alphabet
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

namespace Partition
open Classical
open FH.BR
variable {ι : Type} {I : Finset ι} {B : ι → Box} {Q : Box} {S : Set ℝ}
variable {P : Params} {m n k : ℕ} {Φ : FHG.MPot} {ε₀ : ℝ} {w : Word} {lam : Record}

open FH.HX.Cu.KQ
variable {str β : ℝ} {L ℓ : List Ev} {b : Fin 3 → ℝ} {bs : ι → Fin 3 → ℝ}

variable {ts : Fin n → ℝ} {ev : Fin n → FreeEvent} {X : THist → ℝ≥0∞}
variable {z : State} {Φp : State → ℕ → FHG.MPot}

variable {A : Finset FreeEvent}

def pieceCost (I : Finset ι) (B : ι → Box) (ε₀ : ℝ) : ℝ :=
  2 * ((∑ i ∈ I, (bdC (B i)).card : ℕ) * ε₀)

def seamCost (m : ℕ) (ε₀ : ℝ) : ℝ :=
  (2 * (bdC (FHG.tbox m m)).card + 64) * ε₀

def rawOpen (P : Params) (Φ : FHG.MPot) (m : ℕ) (w : Word) (L ℓ : List Ev) :=
  wL P 0 0 (FHG.PhiOnM Φ (FHG.tbox m m) .open_ []) (FHG.tbox m m)
    (wp m w) (wp m w) (seam m (wp m w) L).timed (cuts m ℓ)

theorem lifted (D : Dv I B (FHG.tbox m m) S)
    (d : Dt m m (wp m w) ts ev)
    (hp : L.Perm ((lst ts ev).filter fun y => Cr I B y.1 y.2)) :
    (wraps m L ++ cuts m (lst ts ev)).Perm (lst ts ev) :=
  split_wrap D (lst_forall.2 fun i => ⟨d.ok i,d.rng i⟩) hp

theorem tor_raw (P : Params) (D : Dv I B (FHG.tbox m m) S) (hm : 2 ≤ m)
    (hΦ : FHGR.U.PotOkM ε₀ Φ) (d : Dt m m (wp m w) ts ev)
    (hp : L.Perm ((lst ts ev).filter fun y => Cr I B y.1 y.2)) :
    FHG.weightT P 0 (FHG.Fld.of 0) Φ (FH.P.TH m m (wp m w) ts ev) ≤
      er (Real.exp (seamCost m ε₀)) * er ((wraps m L).map (ampL P 0 0)).prod *
      rawOpen P Φ m w L (lst ts ev) :=
  tor_pt hm d (lifted D d hp) wrapped unwrapped le_rfl 0 hΦ

theorem tlen (hm : 2 ≤ m) : (FHG.tbox m m).t1 = m := by
  simp [FHG.tbox,Box.t1,show 0 < m by omega]

theorem seam_in (hm : 2 ≤ m) (w : Word) (L : List Ev) :
    InB (FHG.tbox m m) (seam m w L) := by
  intro a h
  obtain ⟨u,v,t,_⟩ := seam_str (le_refl 0) hm w L a h
  exact ⟨u,v,t⟩

set_option maxHeartbeats 600000 in
theorem open_cut (P : Params) (D : Dv I B (FHG.tbox m m) S) (hm : 2 ≤ m)
    (hΦ : FHGR.U.PotOkM ε₀ Φ) (d : Dt m m (wp m w) ts ev)
    (mv : ∀ i, Mv m (ev i)) (cl : run (bT m ts ev) w = some w)
    (htS : ∀ i, ts i ∉ S) (hp : L.Perm ((lst ts ev).filter fun y => Cr I B y.1 y.2))
    (bs : ι → Fin 3 → ℝ) :
    rawOpen P Φ m w L (lst ts ev) * er (Real.exp (∑ i ∈ I, test P m (tH w ts ev) (bs i) (B i))) ≤
      er (Real.exp (pieceCost I B ε₀)) * er ((cuts m L).map (ampL P 0 0)).prod *
      ∏ i ∈ I, locals P Φ m (wp m w) B bs L i (innerList (B i) (lst ts ev)) := by
  by_cases h0 : rawOpen P Φ m w L (lst ts ev) = 0
  · rw [h0,zero_mul]; exact zero_le _
  have so : Srt (lst ts ev) := srt_ofFn ev d.mono
  have rng : ∀ y ∈ cuts m (lst ts ev),
      (FHG.tbox m m).t0 < y.1 ∧ y.1 < (FHG.tbox m m).t1 ∧ y.1 ∉ S := by
    intro y hy
    obtain ⟨i,rfl⟩ := (List.mem_ofFn' _ _).1 (List.mem_filter.1 hy).1
    rw [tlen hm]
    exact ⟨(d.rng i).1,(d.rng i).2,htS i⟩
  obtain ⟨u,v,huv,hw,h⟩ := piece_path D (ℓ:=cuts m (lst ts ev)) (P:=P) (g:=0) (b:=0) le_rfl hΦ
    (seam_in hm (wp m w) L) (e:=.open_) trivial (so.sublist (List.filter_sublist ..))
    rng (cuts_perm hp m) h0
  refine le_trans (mul_le_mul' h le_rfl) ?_
  rw [mul_assoc]
  refine mul_le_mul' le_rfl ?_
  have e : ∀ i ∈ I, (cuts m (lst ts ev)).filter (fun y => inP (B i) y.1 y.2) =
      innerList (B i) (tH w ts ev).2 := fun i hi => inner_cuts D hi _
  rw [Finset.prod_congr (s₂:=I) (g:=fun i => wL P 0 0 (FHG.PhiOnM Φ (B i) .open_ []) (B i) (u i) (v i)
    (piece m (wp m w) L (B i) (u i) (v i)).timed (innerList (B i) (tH w ts ev).2)) rfl
    (fun i hi => by rw [e i hi]; rfl)]
  refine test_prod (h:=tH w ts ev) (z:=wp m w) huv so ?_
  intro i hi x hx t t0 t1
  have a := hw i hi x hx t t0 t1
  rw [e i hi] at a
  exact a.trans (word_opened hm d mv cl (lifted D d hp) t ((D.sub i hi).1 hx))

end Partition
end FH.DT
#print axioms FH.DT.Partition.open_cut
#print axioms FH.DT.Partition.tor_raw


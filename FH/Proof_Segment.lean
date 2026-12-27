/-
A single site's open-interval trajectory. The input at u is after all actions there,
the output at v is just before all actions there.
-/
import FH.R6_Arc
import FH.R4_Refl1
open MeasureTheory FH.C FH.PA FH.PB
open scoped ENNReal
noncomputable section
namespace FH.RiskH.Bridge
open FH.R6
variable {d J : ℕ} [NeZero d] [NeZero J] {P : Params} {hor : Bool}
variable {G : Finset (MkB d J)} {a : ℝ × ℝ × ℝ} {r : ℝ} {Q : Box}
variable {ι : Type} {x : ι → ℝ × ℝ × ℝ} {R : ι → ℝ}

open FHG (er)
open FH.B (gPow)
variable {g : ℝ} {V : CbB d J} {e : ExB d J}

open FH.R4 (En chain TV Srt)
variable {ω : Hs d} {z : Pl d} {l : List En} {u v s t k : ℝ} {q : En}

structure Tracks (ω : Hs d) (z : Pl d) (p : ℝ → Prop) (f : ℝ → ℝ) (l : List En) : Prop where
  sort : Srt l
  forward : ∀ q ∈ l, ∃ i, p (ω.2 i) ∧ At ω z i ∧ q.1 = f (ω.2 i) ∧
    q.2.1 = inL ω z i ∧ q.2.2.1 = outL ω z i
  back : ∀ i, p (ω.2 i) → At ω z i → ∃ q ∈ l, q.1 = f (ω.2 i)

abbrev Seg (ω : Hs d) (z : Pl d) (u v k : ℝ) (l : List En) :=
  Tracks ω z (fun t => u < t ∧ t < v) (fun t => t+k) l

def Checked (ω : Hs d) (z : Pl d) (p : ℝ → Prop) :=
  ∀ i, p (ω.2 i) → At ω z i → vm ω z (ω.2 i) = inL ω z i

abbrev SegOk (ω : Hs d) (z : Pl d) (u v : ℝ) :=
  Checked ω z (fun t => u < t ∧ t < v)

theorem seg_none (h : Seg ω z u v k []) : ∀ i, u < ω.2 i → ω.2 i < v → ¬ At ω z i := by
  intro i hu hv hi
  obtain ⟨_,hq,_⟩ := h.back i ⟨hu,hv⟩ hi
  exact List.not_mem_nil hq

theorem seg_head (h : Seg ω z u v k (q::l)) :
    ∃ i, (u < ω.2 i ∧ ω.2 i < v) ∧ At ω z i ∧ q.1 = ω.2 i + k ∧
      q.2.1 = inL ω z i ∧ q.2.2.1 = outL ω z i ∧
      (∀ j, u < ω.2 j → ω.2 j < ω.2 i → ¬ At ω z j) ∧ Seg ω z (ω.2 i) v k l := by
  obtain ⟨i,hi,ha,he,hb,hc⟩ := h.forward q List.mem_cons_self
  obtain ⟨hmin,hord⟩ := List.pairwise_cons.mp h.sort
  refine ⟨i,hi,ha,he,hb,hc,?_,hord,?_,?_⟩
  · intro j h₁ h₂ hj
    obtain ⟨r,hr,her⟩ := h.back j ⟨h₁,h₂.trans hi.2⟩ hj
    rcases List.mem_cons.mp hr with rfl|hr
    · linarith
    · linarith [hmin r hr]
  · intro r hr
    obtain ⟨j,hj,ha',he',hb',hc'⟩ := h.forward r (List.mem_cons_of_mem _ hr)
    exact ⟨j,⟨by linarith [hmin r hr],hj.2⟩,ha',he',hb',hc'⟩
  · intro j hj ha'
    obtain ⟨r,hr,hr'⟩ := h.back j ⟨hi.1.trans hj.1,hj.2⟩ ha'
    rcases List.mem_cons.mp hr with rfl|hr
    · linarith [hj.1]
    · exact ⟨r,hr,hr'⟩

theorem vl_gap (hut : u ≤ t) (h : ∀ i, u < ω.2 i → ω.2 i ≤ t → ¬ At ω z i) :
    vl ω z t = vl ω z u := by
  by_cases he : ∃ i, ω.2 i ≤ t ∧ At ω z i
  · obtain ⟨i,hi,ha,hm⟩ := last_ex (· ≤ t) he
    have hul : ω.2 i ≤ u := le_of_not_gt (fun hu => h i hu hi ha)
    rw [vl_last hi ha hm,vl_last hul ha (fun j hj => hm j (hj.trans hut))]
  push_neg at he
  rw [vl_none he,vl_none (fun j hj => he j (hj.trans hut))]

theorem seg_run (hc : Can J ω) (huv : u < v) (h : Seg ω z u v k l) (b : Letter) :
    chain l (vl ω z u) = some b ↔ SegOk ω z u v ∧ vm ω z v = b := by
  induction l generalizing u with
  | nil =>
    have h0 := seg_none h
    have h1 : SegOk ω z u v := fun i hi ha => False.elim (h0 i hi.1 hi.2 ha)
    simp only [chain,Option.some.injEq,h1,true_and,vm_eq_vl huv h0]
  | cons a l ih =>
    obtain ⟨i,hi,ha,_,hb,hd,hem,ht⟩ := seg_head h
    have eq : SegOk ω z u v ↔ vl ω z u = a.2.1 ∧ SegOk ω z (ω.2 i) v := by
      rw [hb,← vm_eq_vl hi.1 hem]
      constructor
      · exact fun h' => ⟨h' i hi ha,fun j hj => h' j ⟨hi.1.trans hj.1,hj.2⟩⟩
      · rintro ⟨h₁,h₂⟩ j hj ha'
        rcases lt_trichotomy (ω.2 j) (ω.2 i) with hl|he|hg
        · exact False.elim (hem j hj.1 hl ha')
        · rw [at_uniq hc he ha' ha]
          exact h₁
        · exact h₂ j ⟨hg,hj.2⟩ ha'
    rw [chain,eq,hd,← vl_at hc ha]
    split_ifs with hp
    · simpa only [hp,true_and] using ih hi.2 ht
    · simp [hp]

theorem seg_prefix (hc : Can J ω) (h : Seg ω z u v k l) (hs : SegOk ω z u v)
    (hu : u ≤ t) (hv : t < v) :
    chain (l.filter fun a => decide (a.1 ≤ t+k)) (vl ω z u) = some (vl ω z t) := by
  induction l generalizing u with
  | nil =>
    have h0 := seg_none h
    rw [vl_gap hu (fun i hi h' => h0 i hi (h'.trans_lt hv))]
    rfl
  | cons a l ih =>
    obtain ⟨i,hi,ha,he,hb,hd,hem,ht⟩ := seg_head h
    by_cases hit : ω.2 i ≤ t
    · have ha' : vl ω z u = a.2.1 := by rw [hb,← vm_eq_vl hi.1 hem]; exact hs i hi ha
      rw [List.filter_cons_of_pos (by simpa [he] using hit),chain,if_pos ha',hd,← vl_at hc ha]
      exact ih ht (fun j hj => hs j ⟨hi.1.trans hj.1,hj.2⟩) hit
    · have hn : (a::l).filter (fun a => decide (a.1 ≤ t+k)) = [] := by
        refine List.filter_eq_nil_iff.mpr fun b hbl => ?_
        simp only [decide_eq_true_eq]
        rcases List.mem_cons.mp hbl with rfl|hm
        · linarith
        · linarith [(List.pairwise_cons.mp h.sort).1 b hm]
      rw [hn,vl_gap hu (fun j hj h' => hem j hj (h'.trans_lt (lt_of_not_ge hit)))]
      rfl

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.seg_run
#print axioms FH.RiskH.Bridge.seg_prefix

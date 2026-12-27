/-
Equivalence of a lifted one-site run and local consistency with the unique seam
letter. The same chain gives the intermediate letters used in occupation.
-/
import FH.Proof_Period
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


def seed (Q : Box) (J : ℕ) (l : List En) (a : Letter) : Letter :=
  (chain (before (cut Q J) l) a).getD .e

theorem chain_cut (hl : Srt l) (s : ℝ) (a b m : Letter) :
    (chain l a = some b ∧ m = (chain (before s l) a).getD .e) ↔
    chain (before s l) a = some m ∧ chain (after s l) m = some b := by
  have eq : chain l a = (chain (before s l) a).bind (chain (after s l)) :=
    (congrArg (fun l => chain l a) (split hl s)).trans (FH.R4.chain_append _ _ _)
  rw [eq]
  cases h : chain (before s l) a with
  | none => simp
  | some y =>
    simp only [Option.bind_some,Option.getD_some,Option.some.injEq]
    constructor
    · rintro ⟨he,rfl⟩; exact ⟨rfl,he⟩
    · rintro ⟨rfl,he⟩; exact ⟨he,rfl⟩

theorem first_run (hc : Can J ω) (hl : Period Q J ω z l) (hlen : Q.len < J)
    (hs : inT Q J 0) {a : Letter} (ha : vl ω z (md J Q.t0) = a) :
    chain (before (cut Q J) l) a = some (ω.1.2.1 z) ↔
      SegOk ω z (md J Q.t0) J ∧ vl ω z J = ω.1.2.1 z := by
  rw [← ha,seg_run hc (md_pos _).2 (seg_across hc hl hlen hs).1,vm_end hc]

theorem second_run (hc : Can J ω) (hl : Period Q J ω z l) (hlen : Q.len < J)
    (hs : inT Q J 0) (b : Letter) :
    chain (after (cut Q J) l) (ω.1.2.1 z) = some b ↔
      SegOk ω z 0 (mdR J Q.t1) ∧ vm ω z (mdR J Q.t1) = b := by
  rw [← vl_start hc z,seg_run hc (mdR_pos _).1 (seg_across hc hl hlen hs).2]

theorem one_site (hc : Can J ω) (hl : Period Q J ω z l) (hlen : Q.len < J)
    {a : Letter} (ha : vl ω z (md J Q.t0) = a) (b : Letter) :
    (chain l a = some b ∧ (inT Q J 0 → ω.1.2.1 z = seed Q J l a)) ↔
      Checked ω z (inT Q J) ∧ vm ω z (mdR J Q.t1) = b ∧
        (inT Q J 0 → vl ω z J = ω.1.2.1 z) := by
  by_cases hs : inT Q J 0
  · simp only [hs,true_implies,seed,chain_cut hl.sort,first_run hc hl hlen hs ha,
      second_run hc hl hlen hs,ok_across hc hlen hs]
    tauto
  · simp only [hs,false_implies,and_true,ok_straight hc hlen hs]
    rw [← ha,seg_run hc (straight_lt hlen hs) (seg_straight hc hl hlen hs)]

theorem before_before (l : List En) (h : t ≤ s) : before t l = before t (before s l) := by
  unfold before
  rw [List.filter_filter]
  refine List.filter_congr fun u _ => ?_
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true]
  exact ⟨fun h' => ⟨h',h'.trans h⟩,And.left⟩

theorem after_before (hl : Srt l) (h : s ≤ t) :
    before t l = before s l ++ before t (after s l) := by
  have h' := congrArg (before t) (split hl s)
  unfold before at h' ⊢
  rw [List.filter_append,List.filter_eq_self.mpr (show ∀ x ∈ l.filter (fun a => decide (a.1 ≤ s)),
    decide (x.1 ≤ t) = true from fun x hx => decide_eq_true ((of_decide_eq_true
      (List.mem_filter.mp hx).2).trans h))] at h'
  exact h'

theorem one_prefix (hc : Can J ω) (hl : Period Q J ω z l) (hlen : Q.len < J)
    {a : Letter} (ha : vl ω z (md J Q.t0) = a)
    (hv : Checked ω z (inT Q J)) (hclose : inT Q J 0 → vl ω z J = ω.1.2.1 z)
    (h0 : 0 < t) (h1 : t < J) (ht : inT Q J t) :
    chain (before (liftClock Q J t) l) a = some (vl ω z t) := by
  by_cases hs : inT Q J 0
  · obtain ⟨hA,hB⟩ := seg_across hc hl hlen hs
    obtain ⟨vA,vB⟩ := (ok_across hc hlen hs).mp hv
    rcases (across_iff hlen hs h0 h1).mp ht with h|h
    · rw [first_clock h,before_before l (s:=cut Q J) (add_le_add_right h1.le _),← ha]
      exact seg_prefix hc hA vA h.le h1
    · have he := (first_run hc hl hlen hs ha).mpr ⟨vA,hclose hs⟩
      rw [second_clock (h.trans (across_lt hlen hs)).le,after_before hl.sort
        (s:=cut Q J) (le_add_of_nonneg_left h0.le),FH.R4.chain_append,he,
        Option.bind_some,← vl_start hc z]
      exact seg_prefix hc hB vB h0.le h
  · have h := (straight_iff hlen hs h0 h1).mp ht
    rw [first_clock h.1,← ha]
    exact seg_prefix hc (seg_straight hc hl hlen hs) ((ok_straight hc hlen hs).mp hv) h.1.le h.2

end FH.RiskH.Bridge
#print axioms FH.RiskH.Bridge.one_site
#print axioms FH.RiskH.Bridge.one_prefix

/- Evaluate the two actual endpoint words. Prescribed actions on the
   time face but outside the cell do not affect letters inside it. -/
import FH.J10_Align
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

open Classical
local notation "tm" => FH.HX.Cu.tmE


def Clean (B : Box) (lam : Record) : Prop :=
  ∀ a ∈ lam.acts, a.u.x ∈ B.sites → B.t0 ≤ a.t → a.t ≤ B.t1 → False

lemma clean {r : ℝ} (hl : Unrestricted 16 Q lam)
    (g : FHGR.InB Q B r) (h : 16 < r) : Clean B lam := by
  intro a ha i s t
  obtain ⟨_,_,_,f,hf⟩ := hl a ha
  obtain ⟨⟨l1,u1⟩,l2,u2⟩ := mem_s.1 i
  have x1 : (B.x1:ℝ) ≤ a.u.x.1 := by exact_mod_cast l1
  have x2 : (B.x2:ℝ) ≤ a.u.x.2 := by exact_mod_cast l2
  have y1 : (a.u.x.1:ℝ) + 1 ≤ B.x1 + B.L1 := by exact_mod_cast (show a.u.x.1+1 ≤ B.x1+B.L1 by omega)
  have y2 : (a.u.x.2:ℝ) + 1 ≤ B.x2 + B.L2 := by exact_mod_cast (show a.u.x.2+1 ≤ B.x2+B.L2 by omega)
  cases f <;> simp only [faceDepth] at hf <;>
    linarith only [hf,h,x1,x2,y1,y2,g.l1,g.l2,g.l3,g.h1,g.h2,g.h3,s,t]

lemma Clean.clear (h : Clean B lam) : Clear B lam :=
  fun a ha z => h a ha z.1 z.2.1.le z.2.2.le

def Top (B : Box) (lam : Record) (ℓ : List Ev) :=
  rst B.sites (wordAt lam.wlo (parent lam ℓ) B.t1)

def read (B : Box) (lam : Record) (ℓ : List Ev) : Record :=
  ⟨first B lam ℓ,Top B lam ℓ,hv B ℓ⟩

lemma split (c : Clean B lam) (hn : ∀ y ∈ ℓ, y.1 ≠ B.t1) {x : Site} (hx : x ∈ B.sites) :
    let a := alx x (parent lam ℓ)
    a.filter (fun q => decide (q.1 ≤ B.t1)) = a.filter (fun q => decide (q.1 ≤ B.t0)) ++
      a.filter (fun q => decide (B.t0 < q.1 ∧ q.1 < B.t1)) := by
  intro a
  have lt : B.t0 < B.t1 := by unfold Box.t1; linarith [B.hlen]
  have h : So' Prod.fst a := alx_sorted (chron_so _) x
  conv_lhs => rw [split_at Prod.fst (h.filter _ : So' Prod.fst
    (a.filter (fun q => decide (q.1 ≤ B.t1)))) B.t0]
  rw [List.filter_filter,List.filter_filter]
  congr 1
  · refine List.filter_congr fun q _ => ?_
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨And.left,fun l => ⟨l,l.trans lt.le⟩⟩
  · refine List.filter_congr fun q hq => ?_
    have ne : q.1 ≠ B.t1 := by
      obtain ⟨e,he,rfl⟩ := List.mem_map.1 hq
      obtain ⟨he0,hx'⟩ := List.mem_filter.1 he
      obtain ⟨i,hi,rfl⟩ := of_decide_eq_true hx'
      rcases List.mem_append.1 ((FH.Fin.chron_perm (lam.timed ++ ℓ.map tm)).mem_iff.1 he0) with he | he
      · obtain ⟨b,hb,rfl⟩ := List.mem_map.1 he
        rw [List.mem_singleton.1 hi] at hx
        intro eq
        change b.t = B.t1 at eq
        exact c b hb hx (eq.symm ▸ lt.le) eq.le
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.1 he
        exact hn y hy
    rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨fun l => ⟨l.1,l.2.lt_of_ne ne⟩,fun l => ⟨l.1,l.2.le⟩⟩

lemma top_eq (hs : Srt ℓ) (c : Clean B lam) (hn : ∀ y ∈ ℓ, y.1 ≠ B.t1)
    (hr : ∃ v, run (parent lam ℓ) lam.wlo = some v)
    (hu : u = first B lam ℓ) (hw : last B lam ℓ (cross B ℓ) u = some w) :
    w = Top B lam ℓ := by
  obtain ⟨v,hr⟩ := hr
  funext x
  have m := (run_ch _ _ _).1 hw x
  by_cases hx : x ∈ B.sites
  · have ho : So' Timed.t (parent lam ℓ) := chron_so _
    have t := word_ch ho hr B.t1 x
    rw [split c hn hx,ch_append,word_ch ho hr B.t0 x,Option.bind_some] at t
    rw [aligned _ _ _ hs hx,show u x = wordAt lam.wlo (parent lam ℓ) B.t0 x by
      rw [hu]; exact if_pos hx] at m
    exact (Option.some.inj (m.symm.trans t)).trans (if_pos hx).symm
  · unfold inside at m
    rw [al_out (Ml := ℓ) hx _ _ (List.Perm.refl _)] at m
    have h : u x = w x := Option.some.inj m
    rw [← h,hu]
    simp [first,Top,rst,hx]

end FH.J10
#print axioms FH.J10.top_eq

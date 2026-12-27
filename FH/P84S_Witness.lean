/-
Witness existence for the exact predicates in prefTB on both fitting
charts. Time reversal uses the success hypothesis only on the host.
-/
import FH.P84S_Spatial
open FH.PA FH.PB FH.R6
noncomputable section
namespace FH.P84S
variable {d J : ℕ} [NeZero d] [NeZero J]
    {X Y : Finset Cell} {h k : History}

abbrev shows (d J : ℕ) [NeZero d] (X : Finset Cell) (h : History) :=
  Shw (J:=J) (d:=d) (window d J X) (view d J X h)

abbrev letter (h : History) (p : Site × ℝ) := wordAt h.w h.acts p.2 p.1

lemma letter_shift (h : History) (x : Site) (i : ℤ) (p : Site × ℝ) :
    letter (h.shift x i) (shiftP x i p) = letter h p :=
  wordAt_shift x i h p.2 p.1

theorem Motion.Views.witness_axis {m : Motion} (o : m.Views X h Y k)
    (hd : 2 ≤ d) (ht : m.t = .keep)
    (hy : Y = X.image m.cell)
    (hw : ∀ p, letter k (m.point p) = letter h p)
    (ex : ∃ ω : HB d J, Shw X h ω) :
    ∃ ω : HB d J, Shw Y k ω := by
  obtain ⟨ω,e⟩ := ex
  obtain ⟨ν,hi,he⟩ := m.spatial ω
  refine ⟨ν,fun z hz t ts => ?_⟩
  rw [hy] at hz
  obtain ⟨z,hz₀,rfl⟩ := Finset.mem_image.mp hz
  have ts' : t ∈ cellTime z.2 := by simpa only [cell,ht,Sign.idx] using ts
  have hp : tp d (m.cell z).1 = m.pl (tp d z.1) := (m.pl_tp _).symm
  rw [hp]
  constructor
  · rw [m.spatial_word hd ht hi he, (e z hz₀ t ts').1]
    have eq := hw (z.1,t)
    simpa only [point,cell,ht,Sign.real] using eq.symm
  · rintro a ⟨u,hu,eu⟩
    have hv : (m.unit u).1 = tp d z.1 := (congrArg m.pl eu).trans (m.pl_pl _)
    rw [he,(e z hz₀ t ts').2 _ ⟨m.unit u,m.mem_uo.mpr hu,hv⟩]
    have eq := o.occ (d:=d) (s:=t) (a:=m.ac a)
    simpa only [ht,Sign.real,m.ac_ac] using eq.symm

namespace Dir
variable (r : Dir) (d J : ℕ) (X : Finset Cell)

theorem word_view (hs : r.safe h) (p : Site × ℝ)
    (hp : r = .time → p.2 - (sT J X : ℝ) ∉ h.acts.map Timed.t) :
    letter (view d J (X.image r.cell) (r.hist h)) ((r.centred d J X).point p) =
      letter (view d J X h) p := by
  let q := (p.1 - sA d X,p.2 - (sT J X : ℝ))
  have e : shiftP (sA d X) (sT J X) q = p := by
    simp [q,shiftP,Prod.fst_sub,Prod.snd_sub]
  rw [← e,r.shifted_point]
  unfold view
  rw [letter_shift,letter_shift]
  cases r with
  | axis b => exact word_grefl b _ _ _
  | time =>
    refine word_grev hs (s:=q.2) (x:=q.1) ?_
    intro a ha et
    exact (hp rfl (List.mem_map.mpr ⟨a,ha,et⟩)).elim

variable [NeZero d] [NeZero J]

theorem witness (hd : 2 ≤ d) (hj : 4 ≤ J)
    (fx : fits d J X) (fy : fits d J (X.image r.cell)) (hs : r.safe h) :
    (∃ ω, shows d J (X.image r.cell) (r.hist h) ω) ↔ ∃ ω, shows d J X h ω := by
  have o := r.views d J X hs
  cases r with
  | time =>
    unfold shows view
    simp only [hist]
    rw [witness_iff hd (indoor hj fy) (safe_shift (safe_grev hs) _ _),
      witness_iff hd (indoor hj fx) (safe_shift hs _ _)]
    exact ⟨o.symm.display,o.display⟩
  | axis b =>
    have ht : ((axis b).centred d J X).t = .keep := by cases b <;> rfl
    have hw := fun p => (axis b).word_view d J X hs p (by simp)
    refine ⟨o.symm.witness_axis hd ht ?_ ?_,
      o.witness_axis hd ht ((axis b).window_image d J X) hw⟩
    · rw [window_image,Finset.image_image]
      simp [Function.comp_def]
    · intro p
      simpa only [Motion.point_point] using (hw (((axis b).centred d J X).point p)).symm
end Dir
end FH.P84S
#print axioms FH.P84S.Motion.Views.witness_axis
#print axioms FH.P84S.Dir.word_view
#print axioms FH.P84S.Dir.witness

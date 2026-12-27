/-
  Operation B. From ordinary ports and seam words, construct every
  witness of the gluing statement. In particular the block word and
  the copied half times are fixed by the actual physical crossings.
-/
import FH.SH_BPlan
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace FH.QG.SH.B
open FH FH.HX.Sh FH.HX.Cu FH.KG FH.QF Finset Classical
local notation "er" => ENNReal.ofReal
variable {Q : Box} {m b : ℕ} {r : CellRec} {v : V3_D} {S : State} {c : DConst}
    {Pal : Palette} {lam : Record} {C A R CH ε a : ℝ} {K : Kit}
    {d : Frame Q m b r} {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2}

def named (I : Finset Face) := if h : I.Nonempty then Classical.choose h else .tlo
@[simp] theorem named_one (f : Face) : named {f} = f := by
  rw [named, dif_pos (singleton_nonempty _)]
  exact mem_singleton.1 (Classical.choose_spec (singleton_nonempty _))

theorem Plan.realize (h : Plan d Pal S.P lam F Fp C A K)
    (hF : Matches (b+2) (Bd Letter.n (coarse Q (b+2) m) lam) (charge Letter.n m d.hm r) F)
    (hP : Matches (b+2) (Bd Letter.par (coarse Q (b+2) m) lam) (charge Letter.par m d.hm r) Fp)
    (hr : CellRecOk S CH a ε m d.hm v r) (hl : StdPorts Pal S.P Q lam)
    (ho : Ro Q lam (Sm3 (coarse Q (b+2) m))) (he : ExpOk S.P) (hd : D1 S.P c)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hR : (Fintype.card (Rep b) : ℝ) ≤ R)
    (hm : 4 * (C + R + 2) ≤ (m : ℝ))
    (h1 : 1 / Pal.len ≤ (m : ℝ)) (h2 : 1 / Pal.gap ≤ (m : ℝ))
    (hq : qAp S.P m ≤ qpr S.P m / 2) :
  ∃ (h3 : 0 < b) (N M : ℕ) (W Rt : Fin N → Box) (e1 : Fin M → FreeEvent) (Sl : Set (Fin M → ℝ)) (T₀ : Set ℝ) (lev : Option (Fin N) → ℕ) (W₀ : ℝ → Word)
    (tt : (Fin M → ℝ) → ℕ → ℕ → ℕ → Bool → Fin r.n → ℝ) (rt : Fin N → (Fin M → ℝ) → Record) (I : Fin N → Finset Face) (u : Fin N → Face → ℝ),
    N ≤ 6 * (b + 2) ^ 2 ∧ Lay Finset.univ (Bo (blk Q m (b) d.hm h3 r.y) W) Q T₀ lev ∧ (∀ x ∈ Q.sites, W₀ Q.t0 x = lam.wlo x) ∧ (∀ x ∈ Q.sites, W₀ Q.t1 x = lam.whi x) ∧
    (∀ a ∈ lam.acts, a.u.x ∈ Q.sites ∧ Q.t0 < a.t ∧ a.t < Q.t1 ∧ a.t ∉ T₀) ∧ (∀ i, (e1 i).ok Q.sites ∧ (e1 i).isPin = false) ∧ MeasurableSet Sl ∧
    (∀ s ∈ Sl, StrictMono s ∧ ∀ i, Q.t0 < s i ∧ s i < Q.t1 ∧ s i ∉ T₀ ∧ Cr Finset.univ (Bo (blk Q m (b) d.hm h3 r.y) W) (s i) (e1 i)) ∧
    er (Real.exp (-lossB S.P.σ (budget Pal S.P.τ S.P.σ C R) ε (a ^ 2 * (m : ℝ) ^ 3) m)) ≤ er ((S.P.τ / 2) ^ M) * volume Sl ∧
    (∀ s ∈ Sl, (∀ i1 i2 i3 b, tt s i1 i2 i3 b ∈ r.times) ∧
      SameOn (blk Q m (b) d.hm h3 r.y) (ro (blk Q m (b) d.hm h3 r.y) lam W₀ e1 s)
        (shR (Q.x1 + m - r.y.1.1, Q.x2 + m - r.y.1.2) ⌊Q.t0 + m - r.y.2⌋ (r.block m (b) (b) (b) (tt s)))) ∧
    ∀ i, Near c (W i) ∧ (W i).s = m ∧ (∀ f ∉ I i, |u i f| ≤ A) ∧
      ((I i = ∅ ∧ ∀ s ∈ Sl, Regular Pal S.P (W i) (ro (W i) lam W₀ e1 s) (u i)) ∨
       ((I i).Nonempty ∧ (Rt i).s = m ∧ ∀ s ∈ Sl, (∀ b ∈ (rt i s).acts, b.kind = .half) ∧
          RootTests S.P 1 (1 * S.P.C₀) (1 - 14 * S.P.σ) ((m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ) ^ 3)) (a ^ 2 * (m : ℝ) ^ 3) (Rt i) (rt i s) ∧ CondQ S.P (Rt i) (rt i s) ∧
          RawFrom S.P.B (Rt i) (rt i s) (W i) (ro (W i) lam W₀ e1 s) (I i) ∧ (ro (W i) lam W₀ e1 s).added = [] ∧
            FH.X.SepC Pal S.P 7 (Rt i) (rt i s) (W i) (ro (W i) lam W₀ e1 s) (I i) ∧
            RawBox Pal S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 s) (I i) (u i) ∧
            (∀ T ∈ allTiles S.P.B (W i), T.f ∈ I i → Bad S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 s) T → T.width (W i) ≤ (m : ℝ) ^ (1 - 14 * S.P.σ)) ∧
            rawSum S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 s) (I i) ≤ CH * (a ^ 2 * (m : ℝ) ^ 3) ∧
            badVol S.P S.P.h₀ (W i) (ro (W i) lam W₀ e1 s) (I i) ≤ (m : ℝ) ^ (-(9 * S.P.σ)) * (a ^ 2 * (m : ℝ) ^ 3))) := by
  obtain ⟨ord, Sl, hmeas, hvol, hslot⟩ :=
    slots_loss hr he S.P.hτ hε h.count hR hC hm (K.windows Q m b r) Pal
  let M := Fintype.card (All K.U b r)
  let e : Fin M → FreeEvent := fun i => event (K.moves Q m b r (ord i))
  let t : (Fin M → ℝ) → All K.U b r → ℝ := fun s i => s (ord.symm i)
  let W := cells Q (b+2) m d.hm r.y
  let I : Index (b+2) → Finset Face := fun i => fronts b (ix (b+2) i)
  let v' : Index (b+2) → Face → ℝ := fun i => K.anchor (ix (b+2) i)
  let rt := fun i s => raw (ro (W i) lam K.words e s) (named (I i))
  let T := fun s : Fin M → ℝ => tt Q m d.hb (fun j => t s (.inr j))
  have hp {s} (hs : s ∈ Sl) : Play (K.moves Q m b r) (t s) (lst s e) := play_of ord (hslot s hs).1
  have pick {s} (hs : s ∈ Sl) : K.chosen Q m Pal (t s) := (hslot s hs).2
  refine ⟨d.hb, (skin (b+2)).card, M, W, W, e, Sl, Sm3 (coarse Q (b+2) m),
    (fun i => start (b+2) i 2), K.words, T, rt, I, v', B.card_le (by omega), d.part, h.first, h.last,
    fun y hy => ?_, fun i => h.legal (ord i), hmeas, fun s hs => ?_, hvol, fun s hs => ?_, fun i => ?_⟩
  · obtain ⟨hx, ht, ht', -⟩ := hl.wf y hy
    exact ⟨hx, ht, ht', ho.tm y hy⟩
  · refine ⟨(hslot s hs).1, fun i => ?_⟩
    have p := h.timed (pick hs) (ord i)
    rw [show t s (ord i) = s i by simp [t]] at p
    exact p
  · exact ⟨times (pick hs).raw d.hb, h.same (pick hs) (hp hs) hl⟩
  · let u := ix (b+2) i
    have hu := ix_mem (b+2) i
    refine ⟨cell_near hd d.hm u d.x0 d.y0 d.dv, rfl, fun f hf => h.lim u hu f (mt mem_front.2 hf), ?_⟩
    rcases (I i).eq_empty_or_nonempty with hn | hn
    · refine Or.inl ⟨hn, fun s hs => ?_⟩
      have hdt := h.halves (hp hs) hl hu
      have hb := h.balance (pick hs) (hp hs) hl hu hF hP
      have ht := d.site_gap hl (hp hs) (pick hs).raw hu (h.std (pick hs) hu) K.words
      change X.SiteGap Pal _ (I i) at ht
      rw [hn] at ht
      refine ⟨hdt.1, hdt.2, fun f => ?_, ht.imp fun h0 => h0 (by simp) (by simp), hb.1, hb.2⟩
      exact (h.ordinary _ (pick hs) _ (hp hs) u hu f fun hf =>
        (show f ∉ I i by rw [hn]; simp) (mem_front.2 hf)).reg
    · refine Or.inr ⟨hn, rfl, fun s hs => ?_⟩
      obtain ⟨f, hf⟩ := hn
      have hf' : Front b u f := mem_front.1 hf
      have heq : I i = {f} := hf'.single
      have hdt := h.halves (hp hs) hl hu
      have hb := h.balance (pick hs) (hp hs) hl hu hF hP
      have hw := h.wall (pick hs) (hp hs) hl hu hf'
      have ht := d.site_gap hl (hp hs) (pick hs).raw hu (h.std (pick hs) hu) K.words
      have hnew := d.sep_new hl (hp hs) (pick hs).raw hu (h.std (pick hs) hu) hf' h1 h2 (pick hs) K.words
      change X.SiteGap Pal _ (I i) at ht
      rw [heq] at ht
      simp only [rt, heq, named_one]
      exact raw_ready (copy_cell hw) hdt.2 hr (wall_times (pick hs).raw d.hb u true)
        (wall_times (pick hs).raw d.hb u false) d.dv hq hd he.σpos hdt.1 hb.1 hb.2
        (fun g hg => (h.ordinary _ (pick hs) _ (hp hs) u hu g (fun h0 => hg (hf'.unique h0))).reg)
        hnew ht

#print axioms Plan.realize
end FH.QG.SH.B

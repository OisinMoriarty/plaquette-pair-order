/-
D.14, simultaneous witnesses for the pure and exceptional cubes and
the lower bound obtained by integrating over the same time slots.
-/
import FH.QF_Ready
import FH.QF_Glue
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.QF
open FH FH.HX.Sh FH.HX.Cu FH.R4 FH.BR FH.QG FH.KG FH.Fin

set_option maxHeartbeats 2400000 in
theorem pack {Pal : Palette} {S : State} {Q : Box} {lam : Record} {v : Face → ℝ}
    {c : DConst} {k a θ ω Hb Cm : ℝ} {qP m J : ℕ} {ext : Ext}
    {pure exc : Finset Dq} {vel : Dq → V3_D}
    {F : Fin 3 → N3 → ℤ} {Fp : Fin 3 → N3 → ZMod 2}
    (H : Gn Pal S.P Q lam v k c.cP a qP m J)
    (hP : PotOk S.P S.Φ) (hM : DR.MeasOk S.Φ) (hE : Supp S.Φ) (he : ext.ok Q lam)
    (hslot : 10 ≤ Pal.N) (hk : κG k c.cP J ≤ k) (hl : (lam.acts.length:ℝ) ≤ 28 * Q.s^2)
    (htm : 4 * (Cavoid (2^J) + Ctime (2^J) + 1) / Pal.len ≤ Q.s)
    (hθ : θ ∈ Set.Ico 0 c.cP) (hI : Fc3 (pure ∪ exc) J)
    (hin : ∀ q ∈ pure, ∀ i, qlo J q i ≠ 0 ∧ qhi J q i ≠ 2 ^ J)
    (f : Fl Pal S.P Q lam k c.cP a ω Hb Cm qP m J θ pure exc vel F Fp) :
    ∃ (N : ℕ) (Sl : Set (Fin N → ℝ)) (V : Dq → Box) (rV : Dq → (Fin N → ℝ) → Record), Sl.Nonempty ∧
        ∑ q ∈ pure ∪ exc, (V q).vol = Q.vol ∧ (∀ q ∈ pure ∪ exc, (V q).s = 2 ^ (J - q.1) * m) ∧
        (∀ q ∈ pure, X.CutConv (V q) ∧ (V q).OnLattice ∧ (V q).L1 = 2 ^ (J - q.1) * m ∧ (V q).L2 = 2 ^ (J - q.1) * m ∧
          (V q).len = 2 ^ (J - q.1) * m ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (V q).x1 - Q.ph.o.1 ∧ ((b₀ * qP : ℕ) : ℤ) ∣ (V q).x2 - Q.ph.o.2 ∧
          (∃ i : ℤ, (V q).t0 = θ + i * c.cP) ∧ ∀ t ∈ Sl, PortsB Pal S.P a ω (J - q.1) (vel q) (V q) (rV q t)) ∧
        (∀ q ∈ exc, Near (c.kk k) (V q) ∧ ∀ t ∈ Sl, InhSharp S.P Cm (40 * Hb * a) (V q) (rV q t)) ∧
        ∀ x : Dq → ℝ, (∀ t ∈ Sl, ∀ q ∈ pure ∪ exc, ∀ e, Ext.ok (V q) (rV q t) e →
            lower (x q) (Zfree S 0 e (V q) (rV q t))) →
          lower (∑ q ∈ pure ∪ exc, x q - Eg S.P.τ (Csurf (2^J)) (Ctime (2^J)) * (Q.s ^ 2 * (1 + Real.log Q.s) ^ 2)) (Zfree S 0 ext Q lam) := by
  classical
  let D := DD Q c.cP qP m J (nn' S.P m) θ (pure ∪ exc) F Fp
  let V := Vq Q c.cP qP m J (nn' S.P m) θ
  let W := WW (Gθ Q c.cP qP m J (nn' S.P m) θ) Q lam Pal S.P.ν F Fp
  let N := Fintype.card D.K
  let A := Av lam Q c.cP qP m J (nn' S.P m) θ (pure ∪ exc)
  have s0 : 0 < Q.s := by linarith [H.s0]
  have δ0 : 0 < (Q.s^6)⁻¹ := by positivity
  have hn : ∀ κ, D.slot κ < Pal.N := fun κ => (f.num.1 κ).trans_le hslot
  obtain ⟨eq,α,good⟩ := timesF D Pal hn f.fit A δ0
    (times_num H.s0 Pal.hlen (H.Avc hI hl θ) (H.crossings f) htm)
  let Sl := Set.univ.pi fun i => Set.Icc (α i) (α i + (Q.s^6)⁻¹)
  let rV := fun (q : Dq) (t : Fin N → ℝ) =>
    recP (V q) lam (lst t fun j => D.evK (eq j)) (W (V q).t0) (W (V q).t1)
  have hrec := fun t (ht : t ∈ Sl) => f.res _ _ (good t ht).2.1 (lst_x D eq t) (good t ht).2.2
  refine ⟨N, Sl, V, rV, ⟨α,fun i _ => ⟨le_rfl,le_add_of_nonneg_right δ0.le⟩⟩,
    vol_fam f.ok f.fam (ph0 Q) (qs J m), fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro q hq
    have u := Finset.mem_union_left exc hq
    obtain ⟨lat,_,_,_,e⟩ := sides H.hm hθ hI u
    obtain ⟨e1,e2,e3⟩ := e (hin q hq)
    obtain ⟨r1,r2,r3⟩ := res_q H.hm hθ hI u (hin q hq)
    unfold qs at e1 e2
    exact ⟨⟨rfl,rfl⟩,lat,by exact_mod_cast e1,by exact_mod_cast e2,e3,r1,r2,r3,fun t ht => (hrec t ht).1 q hq⟩
  · intro q hq
    exact ⟨H.qNear rfl hk hθ hI (Finset.mem_union_right pure hq), fun t ht => (hrec t ht).2 q hq⟩
  · intro x hx
    exact glueD (ph := ph0 Q) (sd := qs J m) (D := D) (Pal := Pal) f.ok f.fam
      (S := S) hP hM hE (W := W) WW_0 WW_1 f.ro he eq α H.s0 (H.surf hθ hI) (H.crossings f)
      (fun t ht => ⟨(good t ht).1,(good t ht).2.1⟩) x (fun t ht q hq => hx t ht q hq .open_ trivial)
end FH.QF
#print axioms FH.QF.pack

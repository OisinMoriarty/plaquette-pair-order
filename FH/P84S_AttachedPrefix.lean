/-
The attached-mark comparison has the same outer reduction as the
zero-field comparison. In particular there is no additional condition
on either prefix argument or on any stage invariant.
-/
import FH.P84S_AttachedStage
import FH.P84S_Prefix
open FH.C FH.PA FH.HI FH.R6
open FH.PB hiding stB prefTB prefB valB mrX mkS SymT
open FHG hiding Fld C17
noncomputable section
namespace FH.P84S.Attached
open FHGR.U (Adm3)

variable {n : ℕ} [NeZero n] {P : Params} {r : Dir} {X : Finset Cell}

/-- A single local comparison. Only the initial family enters. -/
def Bridge (r : Dir) (n : ℕ) [NeZero n] (X : Finset Cell) (ρ₀ ρ : ℝ)
    {P : Params} (F₀ : Fam (pmC n n P true) 0) : Prop :=
  ∃ (I : Fixed.LocI (pmC n n P true) (pmC n n P true) 0 ρ₀ ρ)
    (rel : F₀.ι → F₀.ι → Prop), FR I F₀ F₀ rel ∧ I.φ = (r.centred n n X).rc ∧
    (∀ S : Finset (RC n n), hul S = img n n X → S ⊆ I.W) ∧
    (∀ S : Finset (RC n n), hul S = img n n (X.image r.cell) → S ⊆ I.W') ∧
    ∀ (h : History) (mk : FHG.Marks), r.safe h → ∀ ω ω' : HB n n, shows n n X h ω →
      shows n n (X.image r.cell) (r.hist h) ω' → ∀ S : Finset (RC n n), hul S = img n n X →
        I.HR S (ω, selected n n X mk) (ω', selected n n (X.image r.cell) (mk.map r.point))

variable {D : Local} {b : SBas D} {cst : CstF} {F : Fix3} {q : Par} {μ m : ℝ}
    {h : History} {ρ : ℝ} {k : ℕ}

theorem fibre (hn : 4 ≤ n) (fx : fits n n X) (fy : fits n n (X.image r.cell))
    (hs : r.safe h) (mk : FHG.Marks)
    (hb : Bridge r n X q.R₀ ρ
      (famC (F0B b q.ε (Pm' D F q μ m) true n n (cq cst F q).κ 0)))
    (hr : ∀ i < k, q.R₀ ≤ (cq cst F q).Rj q.R₀ i ∧ (cq cst F q).Rj q.R₀ i ≤ ρ ∧
      0 ≤ (cq cst F q).Rj q.R₀ i)
    (hv : ∀ i < k, FH.CN.SInv (stB D b cst F q μ m n n true 0 i).1
      (stB D b cst F q μ m n n true 0 i).2 ((cq cst F q).Rj q.R₀ i) (2 ^ i)) :
    prefTB D b cst F q μ m n n k FHG.Fld.zero 0 X h mk =
    prefTB D b cst F q μ m n n k FHG.Fld.zero 0 (X.image r.cell) (r.hist h) (mk.map r.point) := by
  classical
  obtain ⟨I,rel,h0,hφ,w1,w2,w3⟩ := hb
  obtain ⟨ru,_,hU,-⟩ := stage_iso I (cq cst F q) q.R₀ h0 k hr hv hv k le_rfl
  unfold prefTB
  rw [if_pos fx,if_pos fy]
  by_cases hp : 0 = (0 : ℝ) ∧ pinIn X h
  · rw [if_pos hp,if_pos ⟨rfl,(Dir.pin hs X).mpr hp.2⟩]
  rw [if_neg hp,if_neg fun p => hp ⟨rfl,(Dir.pin hs X).mp p.2⟩]
  unfold valB
  have e := r.witness n n X (by omega) hn fx fy hs
  by_cases w : ∃ ω, shows n n X h ω
  swap
  · rw [dif_neg w,dif_neg fun v => w (e.mp v)]
  have w' := e.mpr w
  rw [dif_pos w,dif_pos w']
  refine hU.bi.tsum (fun u hu => w1 _ (by by_contra h; exact hu (if_neg h)))
    (fun u hu => w2 _ (by by_contra h; exact hu (if_neg h))) fun u u' huu => ?_
  obtain ⟨-,s2⟩ := hU.sub u u' huu
  let U := (stB D b cst F q μ m n n FHG.Fld.zero.hor 0 k).1
  have s3 : hul (d:=n) (J:=n) (U.sup u') = img n n (X.image r.cell) ↔
      hul (d:=n) (J:=n) (U.sup u) = img n n X := by
    rw [hφ] at s2
    refine Iff.trans (Eq.congr_left (congrArg (fun S => hul (d:=n) (J:=n) S) (s2.trans ?_)))
      (r.fibres n n X (U.sup u))
    exact congrArg (fun i => @Finset.image _ _ i (r.centred n n X).rc _) (Subsingleton.elim _ _)
  by_cases hh : hul (d:=n) (J:=n) (U.sup u) = img n n X
  · rw [if_pos hh,if_pos (s3.mpr hh)]
    exact congrArg Complex.re (hU.val u u' huu _ _ (w3 h mk hs _ _ w.choose_spec w'.choose_spec _ hh)
      ⟨_,cx_zero⟩)
  · rw [if_neg hh,if_neg (mt s3.mp hh)]

variable [FHGR.U.Item3]

set_option maxHeartbeats 800000 in
theorem sym_of_local {Cf : ℝ → ℝ} {t₁ : Fix3 → Thr} (hD : D.Good)
    (h₁ : CstB6 Cf D cst t₁) (A : ℝ)
    (locality : ∀ (P : Params) (ε κ ρ₀ ρ : ℝ) (n : ℕ) [NeZero n] (X : Finset Cell) (r : Dir),
      0 < ε → 0 ≤ κ → A ≤ ρ₀ → Scale n X ρ₀ ρ →
      Bridge r n X ρ₀ ρ (famC (F0B b ε P true n n κ 0))) :
    FH.SY.SymR D b cst := by
  classical
  obtain ⟨Cv,hv,h₁⟩ := h₁
  let R : Cst → ℝ := fun c => if h : c.Ok ∧ 256 ≤ c.Cv then
    (FH.CN.sinvC c h.1 h.2).choose else 0
  intro F hF hτ
  obtain ⟨_,_,h₁⟩ := h₁ F hF hτ
  refine ⟨(t₁ F).sup ⟨0,fun a b' r e => max (max 2800 A) (R (cst F a b' r e)),1,one_pos⟩,
    fun q hq μ S _ _ k _ => ?_⟩
  obtain ⟨⟨⟨ok,cv,-⟩,e₁,-⟩,-⟩ := h₁ q hq.left
  set c := cq cst F q with hc
  have hlo : max 2800 A ≤ q.R₀ := (le_max_left _ _).trans hq.right.R.2
  have h28 := (le_max_left _ _).trans hlo
  have hA := (le_max_right _ _).trans hlo
  have hR : R c ≤ q.R₀ := (le_max_right _ _).trans hq.right.R.2
  have hG : c.Ok ∧ 256 ≤ c.Cv := ⟨ok,by rw [cv]; exact hv⟩
  have hR' : R c = (FH.CN.sinvC c hG.1 hG.2).choose := dif_pos hG
  obtain ⟨-,sv⟩ := (FH.CN.sinvC c hG.1 hG.2).choose_spec
  rw [hR'] at hR
  have eR : ∀ i, c.Rj q.R₀ i = FHG.Rj F q i := fun i => by
    unfold FH.C.Cst.Rj FHG.Rj; rw [e₁]
  have mo : ∀ i j, i ≤ j → FHG.Rj F q i ≤ FHG.Rj F q j :=
    fun i j h => Rj_mono hF (by linarith : 0 < q.R₀) j h
  have r₀ : FHG.Rj F q 0 = q.R₀ := by unfold FHG.Rj; rw [pow_zero,mul_one]
  have lo : ∀ i, q.R₀ ≤ FHG.Rj F q i := fun i => r₀ ▸ mo 0 i (Nat.zero_le _)
  have h₂ : ∀ i, 2800 ≤ FHG.Rj F q i := fun i => h28.trans (lo i)
  have κ0 : 0 ≤ c.κ := by have := ok.k; have := le_max_right c.Ccl 0; linarith
  let m := FH.P.mP D q.ε μ
  have key : ∀ (r : Dir) X h mk, r.safe h →
      prefB D b cst F q μ m k FHG.Fld.zero 0 (X.image r.cell) (r.hist h) (mk.map r.point) =
      prefB D b cst F q μ m k FHG.Fld.zero 0 X h mk := by
    intro r X h mk hs
    cases k with
    | zero => rw [R6.prefB_zero,R6.prefB_zero]
    | succ k =>
      obtain ⟨hn,en⟩ := sid_ge (FHG.Rj F q (k+1))
      let n := sid (FHG.Rj F q (k+1))
      unfold prefB
      by_cases hx : X.Nonempty ∧ (FH.cdiam X : ℝ) ≤ 9 * FHG.Rj F q k
      swap
      · have hy : ¬((X.image r.cell).Nonempty ∧ (FH.cdiam (X.image r.cell) : ℝ) ≤ 9 * FHG.Rj F q k) :=
          by rwa [r.diam,Finset.image_nonempty]
        rw [outside hn h₂ mo eR _ hy,outside hn h₂ mo eR _ hx]
      have z : Scale n X q.R₀ (FHG.Rj F q k) :=
        ⟨en,h28,lo k,(mul_le_mul_of_nonneg_left (mo k (k+1) (by omega)) (by norm_num : 0 ≤ (200:ℝ))).trans hn,
          hx.1,hx.2⟩
      have hn4 : 4 ≤ n := by have := z.size; omega
      let P := Pm' D F q μ m
      have hb := locality P q.ε c.κ _ _ n X r hq.left.e.1 κ0 hA z
      have h₀ := fun a => FH.CN.fam0 (J:=n) hD b hq.left.e.1 P true en hn4 c κ0 0 h28 a
      have v := sv q.R₀ hR n n P true 0 _ (fun a => (h₀ a).1) (fun a => (h₀ a).2)
      exact (fibre hn4 z.fits (z.image r).fits hs mk hb (k:=k+1) (fun i hi => by
        rw [eR]; exact ⟨lo i,mo i k (by omega),by linarith [h₂ i]⟩) (fun i _ => v i)).symm
  exact ⟨fun X h mk hs => key .time X h mk hs,fun a X h mk => key (.axis a) X h mk trivial⟩
end FH.P84S.Attached
#print axioms FH.P84S.Attached.fibre
#print axioms FH.P84S.Attached.sym_of_local

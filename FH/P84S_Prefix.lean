/-
Reduction for SymR. The small-support estimate uses the original
sup_ball and wid, as in CN_Can. A local comparison is needed only at
zero field, on the prescribed torus, for the initial family and one cube.
-/
import FH.P84S_Fibre
import FH.SY_MeasR
open FH.C FH.PA FH.HI FH.R6
open FH.PB hiding stB prefTB prefB valB mrX mkS SymT prefB_zero
open FHG hiding Fld C17
open FHGR.U (Adm3)
noncomputable section
namespace FH.P84S

variable {D : Local} {b : SBas D} {cst : CstF}
    {F : Fix3} {q : Par} {μ m : ℝ} {k n : ℕ} [NeZero n]

lemma outside (hn : 200 * FHG.Rj F q (k+1) ≤ n)
    (hR : ∀ i, 2800 ≤ FHG.Rj F q i)
    (mo : ∀ i j, i ≤ j → FHG.Rj F q i ≤ FHG.Rj F q j)
    (eR : ∀ i, (cq cst F q).Rj q.R₀ i = FHG.Rj F q i)
    (X : Finset Cell) (hX : ¬(X.Nonempty ∧ (FH.cdiam X : ℝ) ≤ 9 * FHG.Rj F q k))
    (h : History) (mk : FHG.Marks) :
    prefTB D b cst F q μ m n n (k+1) FHG.Fld.zero 0 X h mk = 0 := by
  classical
  unfold prefTB valB
  split_ifs with _ hf w
  · rfl
  · refine (tsum_congr fun u => if_neg fun hu => hX ⟨hf.1,?_⟩).trans tsum_zero
    obtain ⟨i,hi,x,e⟩ := FH.CN.sup_ball (cq cst F q) q.R₀
      (famC (F0B b q.ε (Pm' D F q μ m) FHG.Fld.zero.hor n n (cq cst F q).κ 0)) (k+1) u
    have eq : (stB D b cst F q μ m n n FHG.Fld.zero.hor 0 (k+1)).1.sup u =
        Bl x (4 * FHG.Rj F q i) := by rw [← eR]; exact e
    rw [eq] at hu
    have hi₀ := hR i
    have hi₁ := mo i (k+1) hi.le
    exact (FH.CN.wid hf hu (by linarith) (by linarith) (by linarith)).trans
      (by linarith [mo i k (by omega)])
  · rfl
  · rfl

structure Scale (n : ℕ) (X : Finset Cell) (ρ₀ ρ : ℝ) : Prop where
  even : Even n
  low : 2800 ≤ ρ₀
  range : ρ₀ ≤ ρ
  high : 200 * ρ ≤ n
  ne : X.Nonempty
  diam : (FH.cdiam X : ℝ) ≤ 9 * ρ

lemma Scale.size {X : Finset Cell} {ρ₀ ρ : ℝ} (s : Scale n X ρ₀ ρ) :
    560000 ≤ n := by
  exact_mod_cast (show (560000 : ℝ) ≤ n by linarith [s.low,s.range,s.high])

lemma Scale.fits {X : Finset Cell} {ρ₀ ρ : ℝ} (s : Scale n X ρ₀ ρ) :
    PA.fits n n X := by
  have h : 4 * FH.cdiam X + 16 ≤ n := by
    exact_mod_cast (show (4 * FH.cdiam X + 16 : ℝ) ≤ n by
      linarith [s.low,s.range,s.diam,s.high])
  exact FH.CN.fits_small s.ne h h

lemma Scale.image {X : Finset Cell} {ρ₀ ρ : ℝ} (s : Scale n X ρ₀ ρ) (r : Dir) :
    Scale n (X.image r.cell) ρ₀ ρ :=
  ⟨s.even,s.low,s.range,s.high,s.ne.image _,by rw [r.diam]; exact s.diam⟩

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
    | zero => rw [prefB_zero,prefB_zero]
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
end FH.P84S
#print axioms FH.P84S.outside
#print axioms FH.P84S.Scale.fits
#print axioms FH.P84S.sym_of_local

/-
Local comparison of a pair of hull fibres for the actual zero-rate,
zero-field potential. Witnesses are arbitrary choices. No covariance
of the choice operation itself is required.
-/
import FH.P84S_FixedStage
import FH.P84S_Witness
import FH.P84S_Markers
import FH.CN_Can
open FH.C FH.PA FH.HI FH.R6
open FH.PB hiding stB prefTB prefB valB mrX mkS SymT
open FHG hiding Fld C17
noncomputable section
namespace FH.P84S

variable {n : ℕ} [NeZero n] {P : Params} {r : Dir} {X : Finset Cell}

theorem wi_at_zero (Q : (pmC n n P true).Cb) (p : (pmC n n P true).Hist)
    (y : Fixed.ZeroFld) : (pmC n n P true).wi Q y p = 1 := by
  rw [y.property]
  change wiT Q.1 P true n 0 p.1 = 1
  simp [wiT, ta_zero]

lemma cx_zero : FH.W.cx FHG.Fld.zero = 0 := by
  funext i
  fin_cases i <;> simp [FH.W.cx,FHG.Fld.zero]

/-- A single local comparison. Only the initial family enters. -/
def Bridge (r : Dir) (n : ℕ) [NeZero n] (X : Finset Cell) (ρ₀ ρ : ℝ)
    {P : Params} (F₀ : Fam (pmC n n P true) 0) : Prop :=
  ∃ (I : Fixed.LocI (pmC n n P true) (pmC n n P true) 0 ρ₀ ρ)
    (rel : F₀.ι → F₀.ι → Prop), Fixed.FR I F₀ F₀ rel ∧ I.φ = (r.centred n n X).rc ∧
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
  obtain ⟨ru,_,hU,-⟩ := Fixed.stage_iso I (cq cst F q) q.R₀ h0 k hr hv hv k le_rfl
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

end FH.P84S
#print axioms FH.P84S.wi_at_zero
#print axioms FH.P84S.fibre

/-
FH.PB_A7: **the last clause of `InpB`, `Zrep(F_0) = ZexP`, reduced to Lemma A.6, Lemma A.7 and Lemma A.10(1)**, each a separate NAMED statement about the definite objects of FH.PA_Let, FH.PA_F0, FH.PB_F0.
`A6S` (A19); `Mid` = right side of (A20) with tilts, slope, pins and centring; `A7S` (A20), from (A19) and (A16), and (A16) is PROVED (`A16_all`); `A25S`: `Γ_Z < ∞` ((A25), needed since `F_0` contains only `Z` with finite `Γ_Z`); `A10S` = A.10(1).
PROVED: `exact_of`, `InpB_of` (the reduction), `SZr_disj` ("Two footprints share a cell or are adjacent exactly when `S_Z ∩ S_{Z'} ≠ ∅`", first sentence of the proof of A.10(1)). No axioms, no `sorry`.
-/
import FH.PB_A16e
import FH.PB_Pref
open MeasureTheory FH.C FH.AR FH.HI FH.PA FHG
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace FH.PB
section
variable {D : Local} (b : SBas D) (ε : ℝ) (P : Params) (hor : Bool) (d J : ℕ) [NeZero d] [NeZero J]
local notation "𝐘" => Ysy b ε hor d
open Classical in
/-- the labels of `α` in `X`, `e` outside: "local entries in the ordered product basis on `X`" are the entries at such labels -/
def onX (X : Finset (Sl d)) (α : Sl d → b.Λ) : Sl d → b.Λ := fun x => if x ∈ X then α x else b.lab .e
/-- the exponent of (A19) -/
def sig19 (X : Finset (Sl d)) (β α : Sl d → b.Λ) : ZMod 2 := ∑ x ∈ X, ((𝐘).par (β x) + (𝐘).par (α x)) * ∑ z ∈ Finset.univ.filter (fun z => z ∉ X ∧ z < x), (𝐘).par (α z)
open Classical in
/-- NAMED: **Lemma A.6, (A19)**, for the letters. Text l. 336-341: `B` even, supported in `X`; `α = β` off `X`; otherwise zero -/
def A6S : Prop := ∀ (l : Lt (FHG.tor d)) (β α : Sl d → b.Λ), sit b (FHG.tor d) (l.mat D ε hor) β α =
  if ∀ x, x ∉ l.X D → β x = α x then AR.sg (sig19 b ε hor d (l.X D) β α) * sit b (FHG.tor d) (l.mat D ε hor) (onX b d (l.X D) β) (onX b d (l.X D) α) else 0
/-- pairwise disjoint and nonadjacent -/
def Apart (Z Z' : Finset (Sl d × Fin J)) : Prop := ∀ c ∈ Z, ∀ c' ∈ Z', c ≠ c' ∧ ¬ cadj (nbS d) J true c c'
open Classical in
/-- `𝒲(ω₁,…,ω_n)`: ordinary paths with the prescribed units at the ports, proxy `e` on the failed pieces, and the veto -/
def W20 (g : ℝ) (y : C.Fld) {n : ℕ} (ω : Fin n → (𝐘).Ω) : ℂ := ∫ ω₀, (pmB d P hor J).w y ω₀ * ∏ i, (if veto b ε hor d J ω₀.1 (ω i) then 1 else 0)
  ∂(pmB d P hor J).mu g (Finset.univ.biUnion fun i => mkB b ε hor d J (ω i, false))
/-- connected footprints -/
abbrev CZ := {Z : Finset (Sl d × Fin J) // FH.A.Hist.CConn (cadj (nbS d) J true) Z}
open Classical in
/-- **right side of (A20)**: unordered families of marked configurations with connected, pairwise disjoint, nonadjacent footprints (slab 1 in rescaled time) -/
def Mid (g : ℝ) (y : C.Fld) : ℂ := ∑' n : ℕ, ((n.factorial : ℂ)⁻¹) * ∑' Z : Fin n → CZ d J, if Pairwise fun i j => Apart d J (Z i).1 (Z j).1 then
  ∫ ω, (∏ i, swF b ε P hor d J y (ω i)) * W20 b ε P hor d J g y ω ∂Measure.pi fun i => ((𝐘).ref (J * 1)).restrict {ω | Valid true ω ∧ foot 1 J ω = (Z i).1} else 0
/-- (A16) at the fields with axis `hor`, all fields -/
def A16S (μ g : ℝ) : Prop := ∀ y : FHG.Fld, y.hor = hor → HasSum (fun l : Lt (FHG.tor d) => ((if l.src = 0 then 1 else (g:ℂ)) * l.fy ![(y.b1 : ℂ), y.b2, y.v, y.s]) • sit b (FHG.tor d) (l.mat D ε y.hor))
      (sit b (FHG.tor d) (Gen D ε μ (FHG.tor d) y g) - Dg b ε μ (FHG.tor d) y - Og b (FHG.tor d) y g)
/-- NAMED: **Lemma A.7, (A20)**, `β = τJ`, periodic trace, with slope, tilts, pins, centring. The two facts used by its proof in the text, (A19) and (A16), are premises. It also contains Lemma A.5(2) (A17), (A18): the entries of `Og` are the amplitudes of the path model (tested numerically, not proved for `Og`) -/
def A7S (μ g : ℝ) : Prop := A6S b ε hor d → A16S b ε hor d μ g → ∀ y : FHG.Fld, y.hor = hor → Mid b ε P hor d J g (FH.W.cx y) = ((FH.P.ZexP D ε μ P.ν d J y g : ℝ) : ℂ)
/-- NAMED: (A25), only finiteness -/
def A25S (κ : ℝ) : Prop := ∀ Z : Finset (Sl d × Fin J), GZ b ε P hor d J κ Z ≠ ⊤
/-- NAMED: **Lemma A.10(1)**: (A20) is the sum over families with disjoint `S_Z` of `∫ ∏ dπ_Z f_Z` against the path measure; the bit `χ_Z` does not matter -/
def A10S (κ g : ℝ) : Prop := A25S b ε P hor d J κ → ∀ y : FHG.Fld, y.hor = hor → Zrep (Pot.zero _) (F0B b ε P hor d J κ g) (FH.W.cx y) = Mid b ε P hor d J g (FH.W.cx y)
/-- **the exact trace**, from the three lemmas; (A16) is proved -/
theorem exact_of (hD : D.Good) (hε : 0 < ε) (hd : 4 ≤ d) {μ κ g : ℝ} (h6 : A6S b ε hor d) (h7 : A7S b ε P hor d J μ g) (h25 : A25S b ε P hor d J κ) (h10 : A10S b ε P hor d J κ g)
    {y : FHG.Fld} (hy : y.hor = hor) : Zrep (Pot.zero _) (F0B b ε P hor d J κ g) (FH.W.cx y) = ((FH.P.ZexP D ε μ P.ν d J y g : ℝ) : ℂ) :=
  (h10 h25 y hy).trans (h7 h6 (fun y _ => A16_all hD b hε μ hd y g) y hy)
/-! ## first sentence of the proof of A.10(1) -/
lemma tj_val (j : Fin J) : ((PA.tj J ((j : ℕ) + 1) : Fin J) : ℕ) = if (j : ℕ) + 1 = J then 0 else (j : ℕ) + 1 := by
  have hj := j.2
  have h : ((PA.tj J ((j : ℕ) + 1) : Fin J) : ℕ) = ((((j : ℕ) : ℤ) + 1) % J).toNat := rfl
  rw [h]; split_ifs with k
  · rw [show (((j : ℕ) : ℤ) + 1) = J by exact_mod_cast k, Int.emod_self]; rfl
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega
/-- neighbours of the cell graph = ends of an edge with a midpoint -/
lemma cadj_iff (c c' : Sl d × Fin J) : cadj (nbS d) J true c c' ↔ ∃ k : Fin 3, nxt (d := d) (J := J) c k = c' ∨ nxt (d := d) (J := J) c' k = c := by
  have t : ∀ a a' : Sl d × Fin J, nxt (d := d) (J := J) a 2 = a' ↔ a.1 = a'.1 ∧ ((a.2 : ℕ) + 1 = a'.2 ∨ (a'.2 : ℕ) = 0 ∧ (a.2 : ℕ) + 1 = J) := fun a a' => by
    have e : nxt (d := d) (J := J) a 2 = (a.1, PA.tj J ((a.2 : ℕ) + 1)) := rfl
    have v := tj_val J a.2; have l1 := a.2.2; have l2 := a'.2.2
    rw [e, Prod.ext_iff, Fin.ext_iff]; refine and_congr Iff.rfl ?_
    show ((PA.tj J ((a.2 : ℕ) + 1) : Fin J) : ℕ) = a'.2 ↔ _
    rw [v]; split_ifs with k <;> constructor <;> omega
  have s0 : ∀ a a' : Sl d × Fin J, nxt (d := d) (J := J) a 0 = a' ↔ (nxt (d := d) (J := 1) (a.1, 0) 0).1 = a'.1 ∧ a.2 = a'.2 := fun a a' => Prod.ext_iff
  have s1 : ∀ a a' : Sl d × Fin J, nxt (d := d) (J := J) a 1 = a' ↔ (nxt (d := d) (J := 1) (a.1, 0) 1).1 = a'.1 ∧ a.2 = a'.2 := fun a a' => Prod.ext_iff
  rw [Fin.exists_fin_succ, Fin.exists_fin_two]
  show _ ↔ (nxt (d := d) (J := J) c 0 = c' ∨ nxt (d := d) (J := J) c' 0 = c) ∨ (nxt (d := d) (J := J) c 1 = c' ∨ nxt (d := d) (J := J) c' 1 = c) ∨ (nxt (d := d) (J := J) c 2 = c' ∨ nxt (d := d) (J := J) c' 2 = c)
  rw [t, t, s0, s0, s1, s1]; unfold cadj nbS
  constructor
  · rintro (⟨h, h1 | h1 | h1 | h1⟩ | ⟨h, h1 | h1 | ⟨-, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩⟩)
    · exact Or.inl (Or.inl ⟨h1, h⟩)
    · exact Or.inl (Or.inr ⟨h1, h.symm⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨h1, h⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨h1, h.symm⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h, Or.inl h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inl h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, Or.inr ⟨h1, h2⟩⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h, Or.inr ⟨h1, h2⟩⟩))
  · rintro ((⟨h1, h⟩ | ⟨h1, h⟩) | (⟨h1, h⟩ | ⟨h1, h⟩) | (⟨h, h1 | ⟨h1, h2⟩⟩ | ⟨h, h1 | ⟨h1, h2⟩⟩))
    · exact Or.inl ⟨h, Or.inl h1⟩
    · exact Or.inl ⟨h.symm, Or.inr (Or.inl h1)⟩
    · exact Or.inl ⟨h, Or.inr (Or.inr (Or.inl h1))⟩
    · exact Or.inl ⟨h.symm, Or.inr (Or.inr (Or.inr h1))⟩
    · exact Or.inr ⟨h, Or.inl h1⟩
    · exact Or.inr ⟨h, Or.inr (Or.inr ⟨rfl, Or.inr ⟨h1, h2⟩⟩)⟩
    · exact Or.inr ⟨h.symm, Or.inr (Or.inl h1)⟩
    · exact Or.inr ⟨h.symm, Or.inr (Or.inr ⟨rfl, Or.inl ⟨h1, h2⟩⟩)⟩
/-- **"Two footprints share a cell or are adjacent exactly when `S_Z ∩ S_{Z'} ≠ ∅`"**, on every torus -/
theorem SZr_disj (Z Z' : Finset (Sl d × Fin J)) : Disjoint (SZr d J Z) (SZr d J Z') ↔ Apart d J Z Z' := by
  classical
  have m0 : ∀ (Z : Finset (Sl d × Fin J)) (c : Sl d × Fin J), ((c, none) : RC d J) ∈ SZr d J Z ↔ c ∈ Z := fun Z c => by unfold SZr; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)
  have m1 : ∀ (Z : Finset (Sl d × Fin J)) (c : Sl d × Fin J) (k : Fin 3), ((c, some k) : RC d J) ∈ SZr d J Z ↔ c ∈ Z ∨ nxt (d := d) (J := J) c k ∈ Z := fun Z c k => by unfold SZr; rw [Finset.mem_filter]; exact and_iff_right (Finset.mem_univ _)
  rw [Finset.disjoint_left]
  constructor
  · intro h c hc c' hc'
    refine ⟨fun e => h ((m0 Z c).2 hc) ((m0 Z' c).2 (e ▸ hc')), fun ha => ?_⟩
    obtain ⟨k, e | e⟩ := (cadj_iff d J c c').1 ha
    · exact h ((m1 Z c k).2 (Or.inl hc)) ((m1 Z' c k).2 (Or.inr (by rw [e]; exact hc')))
    · exact h ((m1 Z c' k).2 (Or.inr (by rw [e]; exact hc))) ((m1 Z' c' k).2 (Or.inl hc'))
  · rintro h ⟨c, o⟩ h1 h2
    cases o with
    | none => exact (h c ((m0 _ _).1 h1) c ((m0 _ _).1 h2)).1 rfl
    | some k =>
      rcases (m1 _ _ _).1 h1 with a | a <;> rcases (m1 _ _ _).1 h2 with a' | a'
      · exact (h c a c a').1 rfl
      · exact (h c a _ a').2 ((cadj_iff d J _ _).2 ⟨k, Or.inl rfl⟩)
      · exact (h _ a c a').2 ((cadj_iff d J _ _).2 ⟨k, Or.inr rfl⟩)
      · exact (h _ a _ a').1 rfl
end
/-! ## the named input of Part C without its last clause -/
section inp
variable [FHGR.U.Item3]
open FHGR.U (Adm3)
/-- NAMED: `InpB` without the exact trace, and the four statements of Part A in its place -/
def InpA (D : Local) (b : SBas D) (cst : CstF) (C₅ Cr : Fix3 → ℝ) (t : Fix3 → Thr) : Prop := ∀ F : Fix3, Adm3 F → F.X.P₀.τ = D.τ → ∀ q : Par, q.Ok F (t F) → 0 < q.ε ∧ ∀ (μ m S : ℝ) (i : ℕ) (g : ℝ), 1 ≤ S →
  InI (FH.P.modelP0 D) F q S μ → Sub (FH.P.modelP0 D) q.ε μ m → 0 ≤ g → g ≤ 1 → ∀ (d J : ℕ) [NeZero d] [NeZero J] (hor : Bool), Even d → Even J → 200 * FHG.Rj F q i ≤ d → 200 * FHG.Rj F q i ≤ J →
    let P := Pm' D F q μ m; let c := cq cst F q; let F₀ := F0B b q.ε P hor d J c.κ g
    4 ≤ d ∧ Mod2 (pmB d P hor J) KiB KtB g agB c (C₅ F) q.R₀ ∧
    Input0 agB c (c.lam q.R₀ 0) (Cr F) (fun L => (pmB d P hor J).per / 3 ≤ (pmB d P hor J).diam L.S) (Zrep (Pot.zero _) F₀) F₀ ∧
    A6S b q.ε hor d ∧ A7S b q.ε P hor d J μ g ∧ A25S b q.ε P hor d J c.κ ∧ A10S b q.ε P hor d J c.κ g
/-- **`InpB` from A.6, A.7, (A25), A.10(1)** and the clauses of Part C -/
theorem InpB_of {D : Local} (hD : D.Good) {b : SBas D} {cst : CstF} {C₅ Cr : Fix3 → ℝ} {t : Fix3 → Thr} (h : InpA D b cst C₅ Cr t) : InpB D b cst C₅ Cr t := by
  intro F hF hτ q hq μ m S i g hS hi hs g0 g1 d J _ _ hor ed eJ hd hJ
  obtain ⟨he, h⟩ := h F hF hτ q hq
  obtain ⟨h4, a1, a2, h6, h7, h25, h10⟩ := h μ m S i g hS hi hs g0 g1 d J hor ed eJ hd hJ
  exact ⟨a1, a2, fun y hy _ => exact_of b q.ε (Pm' D F q μ m) hor d J hD he h4 h6 h7 h25 h10 hy⟩
end inp
end FH.PB
#print axioms FH.PB.exact_of
#print axioms FH.PB.SZr_disj
#print axioms FH.PB.InpB_of

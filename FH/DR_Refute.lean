/-
FH.DR_Refute: second reading of Part D (the working text.md). `OpA'` and `OpA` of FH.D_Stmt2 at degenerate data: the assumption `OpA'`, used by
`D_17_of_citations`, is FALSE whenever its standing data exist: it has no lower threshold on the side depending on `Cm`.
No axioms, no `sorry`.
-/
import FH.D_Stmt2
import FH.Fin_Count
import FH.Fin_Tiles
open MeasureTheory Filter Topology
open scoped ENNReal
noncomputable section
namespace FH.DR
open FH Letter
variable {P₀ : Params} {c : DConst} {S : State}

/-- the pure model: `ε₀ = μ = 0`, `ν = 1`, `Φ = 0`; same exponents, grain and pressure datum -/
def pureP (P : Params) : Params := { P with μ := 0, ν := 1, ε₀ := 0 }
def pureS (S : State) : State := { S with P := pureP S.P, Φ := fun _ _ => 0 }

theorem potOk_zero {P : Params} (h : P.ε₀ = 0) : PotOk P (fun _ _ => 0) where
  reads := fun _ _ _ _ => rfl
  norm := ⟨fun _ => 0, by simp, by simp [h]⟩
  small := by rw [h]; exact zero_le_one
  periods := fun _ _ _ _ _ _ => rfl
  rev := fun _ _ _ => rfl
  nopin := fun _ _ _ => rfl

/-- the standing data of D.0, once satisfied, are satisfied by the pure model -/
theorem pure_ok (h : StateOk P₀ c S) : StateOk P₀ c (pureS S) where
  same := ⟨h.same.τ, h.same.γ, h.same.σ, h.same.ζ, h.same.θ₁, h.same.p₁, h.same.h₀, h.same.C₀, h.same.B, h.same.K⟩
  exp := ⟨h.exp.σpos, h.exp.θpos, h.exp.θγ, h.exp.γhalf, h.exp.p1pos, h.exp.p1lt, h.exp.ζlt, h.exp.s1, h.exp.s2, h.exp.s3,
    h.exp.s4, h.exp.s5, h.exp.pγ, h.exp.d17a, h.exp.d17b⟩
  d1 := ⟨h.d1.h0pos, h.d1.C0pos, h.d1.hspos, h.d1.Cra1, h.d1.Cgen6, h.d1.h0le, by simp [pureS, pureP], h.d1.hh, h.d1.hB, h.d1.cB,
    h.d1.BcP, h.d1.cPb, h.d1.Bdy, h.d1.k0, h.d1.gap, h.d1.sep⟩
  pot := potOk_zero rfl
  supp := supp_zero rfl
  mu := by simp [pureS, pureP]
  nu := by simp [pureS, pureP]
  pr := h.pr
  eps := le_rfl

/-- box `[0,L)² × (1/2, 1/2 + L)` -/
def bx (L : ℕ) (hL : 0 < L) : Box where
  x1 := 0
  x2 := 0
  L1 := L
  L2 := L
  t0 := 1 / 2
  len := L
  s := L
  ph := ⟨(0, 0), false, false, false⟩
  hlen := by exact_mod_cast hL

/-- checkerboard of `c` and `s` -/
def chk (b : Bool) : Word := fun x => if (decide ((x.1 + x.2) % 2 = 0)) = b then .c else .s

theorem chk_n (b : Bool) (x : Site) : (chk b x).n = 1 := by unfold chk; split <;> rfl
theorem chk_par (x : Site) : (chk true x).par - (chk false x).par = 1 := by
  unfold chk; by_cases h : (x.1 + x.2) % 2 = 0 <;> simp [h, par] <;> try decide
theorem chk_nbr (b : Bool) (x : Site) (h : Bool) : (chk b x = .c ∧ chk b (nbr x h) = .s) ∨ (chk b x = .s ∧ chk b (nbr x h) = .c) := by
  have : decide (((nbr x h).1 + (nbr x h).2) % 2 = 0) = !decide ((x.1 + x.2) % 2 = 0) := by
    rw [Bool.eq_iff_iff]; cases h <;> simp [nbr] <;> omega
  unfold chk; rw [this]
  cases b <;> by_cases h : (x.1 + x.2) % 2 = 0 <;> simp [h]

/-- no ordinary move acts on a checkerboard -/
theorem chk_frozen (b : Bool) (R : Finset Site) (x : Site) (h : Bool) (a a₂ a' a₂' : Letter) (ho : (FreeEvent.move x h a a₂ a' a₂').ok R) :
    runUnits (FreeEvent.move x h a a₂ a' a₂').units (chk b) = none := by
  by_contra hne
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hne
  simp only [FreeEvent.units, runUnits, Option.bind_eq_some_iff, Unit1.app] at hv
  obtain ⟨w1, h1, w2, h2, -⟩ := hv
  split at h1
  · next h3 =>
    have h1 := (Option.some.injEq _ _).mp h1
    subst h1
    split at h2
    · next h4 =>
      have hx : nbr x h ≠ x := by cases h <;> simp [nbr, Prod.ext_iff]
      simp only [Function.update_of_ne hx] at h4 h3
      have hm := ho.2.2
      rcases chk_nbr b x h with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] at h3 <;> rw [e2] at h4 <;> subst h3 <;> subst h4 <;>
        cases a' <;> cases a₂' <;> simp [ordMove, blank, single] at hm
    · exact absurd h2 (by simp)
  · exact absurd h1 (by simp)

/-- at `g = 0` the kernel from a checkerboard to a different word is zero, for every potential -/
theorem chk_kernel (P : Params) (b : Fin 3 → ℝ) (Φ : History → ℝ) (Q : Box) (bb : Bool) (w' : Word) (hx : ∃ x ∈ Q.sites, chk bb x ≠ w' x) :
    kernel P 0 b Φ Q (chk bb) w' [] = 0 := by
  by_contra hk
  obtain ⟨n, ev, ts, -, hw⟩ := Fin.kernel_ne hk
  obtain ⟨hok, ⟨v, hv, hvw⟩, hamp⟩ := Fin.weight_ne hw
  have hmem : ∀ a ∈ allActs [] ts ev, ∃ i, a.us = (ev i).units := by
    intro a ha
    have := (Fin.allActs_perm (pres := []) ts ev).mem_iff.1 ha
    simp only [List.nil_append, List.mem_ofFn] at this
    obtain ⟨i, rfl⟩ := this
    exact ⟨i, rfl⟩
  cases hl : allActs [] ts ev with
  | nil =>
    rw [hl] at hv
    have hv := (Option.some.injEq _ _).mp hv
    subst hv
    obtain ⟨x, hx1, hx2⟩ := hx
    exact hx2 (hvw x hx1)
  | cons a l =>
    rw [hl] at hv hmem
    obtain ⟨i, hi⟩ := hmem a (by simp)
    simp only [run, hi] at hv
    cases he : ev i with
    | move x h a₁ a₂ a' a₂' =>
      have hoki := hok i
      rw [he] at hv hoki
      rw [chk_frozen bb Q.sites x h a₁ a₂ a' a₂' hoki] at hv
      exact absurd hv (by simp)
    | pin x a a' =>
      have := hamp i
      rw [he] at this
      simp [amplitude] at this

theorem lower_zero {x : ℝ} : ¬ lower x 0 := by
  unfold lower logZ; simp

/-- the record without actions between the two checkerboards -/
def chkRec : Record := ⟨chk false, chk true, []⟩

theorem lastLevel_self {B : ℕ} (hB : 0 < B) : lastLevel B (B : ℝ) = 0 := by
  unfold lastLevel
  rw [div_self (by exact_mod_cast hB.ne')]; simp

theorem grain (h : StateOk P₀ c S) : ∃ m : ℕ, S.P.B = b₀ * m ∧ 0 < m := by
  obtain ⟨i, hi⟩ := h.d1.Bdy
  exact ⟨2 ^ i, hi, by positivity⟩

theorem onTile_nil (Q : Box) (w w' : Word) (T : Tile) : onTile Q ⟨w, w', []⟩ T = [] := rfl

/-- **`OpA'` is false** as soon as one state satisfies the standing conventions (`StateOk`; so also for the constants of every `Run`).
Side `s = 𝖡`, `Cm > 𝖡`: mobility is not asked at any tile, the end words are the two checkerboards, which no ordinary move changes, and the
kernel is zero. The text (l. 3336: "`r_*` is chosen after `C_m`"; D.12 for `w` large) does not claim the bound at such sides. -/
theorem not_OpA' (Pal : Palette) (hS : StateOk P₀ c S) : ¬ OpA' P₀ c Pal := by
  rintro ⟨C', -, cA, hcA, h⟩
  have hok := pure_ok hS
  obtain ⟨m, hm, hm0⟩ := grain hok
  have hB0 : 0 < (pureS S).P.B := by rw [hm]; exact Nat.mul_pos (by norm_num [b₀]) hm0
  set B := (pureS S).P.B with hBdef
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  obtain ⟨C'', O, h⟩ := h (2 * B) (by positivity)
  have hdvd : b₀ ∣ B := ⟨m, hm⟩
  have hflux : ∀ T, flux (pureS S).P (bx B hB0) chkRec T = 0 := by
    intro T
    have hsum : ∀ (b : Bool) (R : Finset Site), ((count R (chk b) : ℤ) : ℝ) - (1 : ℝ) * R.card = 0 := by
      intro b R; simp [count, chk_n]
    have hν : (pureS S).P.ν = 1 := rfl
    unfold flux chkRec NP
    rw [onTile_nil, hν]
    cases T.f <;> simp [sumDn, count, chk_n]
  refine lower_zero (h (pureS S) hok (bx B hB0) chkRec 0 1 .open_ ?_ le_rfl trivial ?_ le_rfl hcA.le one_pos ?_ |>.trans_eq ?_)
  · -- near-cube
    have h1 := hok.d1.k0
    have h2 := hok.d1.cPb
    have h3 : (0 : ℝ) < b₀ := by norm_num [b₀]
    have hK : 0 ≤ Kn c (bx B hB0).s := by
      unfold Kn; refine le_min (by nlinarith) ?_
      change 0 ≤ (B : ℝ) / 16 + 2 * c.cP
      have := h3.trans_le h2
      positivity
    refine ⟨⟨by simp [bx], by simp [bx], hdvd, hdvd⟩, ?_, ?_, ?_⟩ <;> simpa [bx] using hK
  · -- inherited ports
    refine ⟨by simp [WellFormed, chkRec], by simp [chkRec], ?_, ?_, ?_, ?_, ?_, by simp [chkRec], by simp [chkRec]⟩
    · simp [netCount, count, chkRec, chk_n, sumDn]
    · have : parity (bx B hB0).sites chkRec.whi - parity (bx B hB0).sites chkRec.wlo = 0 := by
        unfold parity chkRec
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl fun x _ => chk_par x]
        simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Box.sites, bx, Finset.card_product, Int.card_Ico, zero_add, sub_zero, Int.toNat_natCast]
        rw [hm]; push_cast
        have : ((b₀ : ℕ) : ZMod 2) = 0 := by decide
        rw [this]; ring
      unfold netParity; rw [this]; simp [chkRec]
    · intro T _
      rw [hflux, abs_zero]
      have hw : 0 ≤ T.width (bx B hB0) := by unfold Tile.width; exact div_nonneg hBr.le (by positivity)
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + T.width (bx B hB0) by linarith)
      positivity
    · intro T _ _
      have hw : 0 ≤ T.width (bx B hB0) := by unfold Tile.width; exact div_nonneg hBr.le (by positivity)
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 + T.width (bx B hB0) by linarith)
      have h0 := hok.d1.h0pos
      have : (KP (bx B hB0) chkRec T : ℝ) = 0 := by unfold KP chkRec; rw [onTile_nil]; simp
      rw [this]; positivity
    · intro T _ hw
      exfalso
      have : T.width (bx B hB0) ≤ B := by
        unfold Tile.width; exact div_le_self hBr.le (one_le_pow₀ (by norm_num))
      linarith
  · intro Q' _ _ _ _ _ h1 h2
    exact absurd h2 (not_lt.2 h1)
  · congr 1
    refine chk_kernel _ _ _ _ _ _ ⟨(0, 0), ?_, by simp [chk, chkRec]⟩
    simp [Box.sites, bx]; exact hB0
#print axioms not_OpA'
end FH.DR

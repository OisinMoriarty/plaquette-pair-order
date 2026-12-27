/-
FH.S0_Root. r_* exists and is unique, so "for every root r" in FH.A.Theorem_0_1 means "for r_*". `Full` is the form to quote.
-/
import FH.HX_RD
import FH.HX_RA
noncomputable section
namespace FH.S0
open FH.A Matrix
theorem phase {d d' : Loc} (hd : d.OK) (hd' : d'.OK)
  (s2 : ∀ v ∈ eig (hraw lU ()) (nsec 2) d.E2, ∃ c : ℂ, v = c • d.v false)
  (s4 : ∀ v ∈ eig (hraw lU ()) (nsec 4) d.E4, ∃ c : ℂ, v = c • d.v true) :
  d'.E2 = d.E2 ∧ d'.E4 = d.E4 ∧ ∃ c : Bool → ℂ, (∀ a, star (c a) * c a = 1) ∧ ∀ a, d'.v a = c a • d.v a := by
  have e2 := hd'.low2.unique hd.low2
  have e4 := hd'.low4.unique hd.low4
  have m2 := hd'.mem2; have m4 := hd'.mem4
  rw [e2] at m2; rw [e4] at m4
  obtain ⟨c2, h2⟩ := s2 _ m2; obtain ⟨c4, h4⟩ := s4 _ m4
  have key : ∀ a (c : ℂ), d'.v a = c • d.v a → star c * c = 1 := by
    intro a c h
    have q : ∀ e : Loc, e.OK → star (e.v a) ⬝ᵥ e.v a = 1 := fun e he => by
      have := he.unit a
      simp only [dotProduct, Loc.v, Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
      rw [← Complex.ofReal_one, ← this]; push_cast; exact Finset.sum_congr rfl fun _ _ => by ring
    have h1 := q d' hd'
    rw [h, star_smul, smul_dotProduct, dotProduct_smul, q d hd] at h1
    simpa using h1
  exact ⟨e2, e4, fun a => if a then c4 else c2, by rintro (_|_); exacts [key _ _ h2, key _ _ h4], by rintro (_|_); exacts [h2, h4]⟩
theorem sec_tr {d d' : Loc} (e2 : d'.E2 = d.E2) (e4 : d'.E4 = d.E4) {c : Bool → ℂ} (hc : ∀ a, star (c a) * c a = 1)
  (h : ∀ a, d'.v a = c a • d.v a) {r v : ℝ} {a b : Bool} (H : SecOrd d' r a b a b v) : SecOrd d r a b a b v := by
  have t : two d' a b = (c a * c b) • two d a b := by
    funext S; simp only [two, h, Pi.smul_apply, smul_eq_mul]; ring
  have hh' : ∀ x, hh l2 d' x = hh l2 d x := fun x => by unfold hh Loc.μat; rw [e2, e4]
  have hk : star (c a * c b) * (c a * c b) = 1 := by
    rw [star_mul']; calc _ = (star (c a) * c a) * (star (c b) * c b) := by ring
      _ = 1 := by rw [hc, hc, one_mul]
  obtain ⟨z, h1, h2⟩ := H
  rw [t, mulVec_smul] at h1 h2; rw [hh', hh'] at h1
  refine ⟨star (c a * c b) • z, ?_, ?_⟩
  · rw [mulVec_smul, h1, smul_smul, hk, one_smul]
  · rw [h2, star_smul, smul_dotProduct, dotProduct_smul]
theorem root_unique {r r' : ℝ} (h : IsRoot r) (h' : IsRoot r') : r = r' := by
  obtain ⟨d, hd, s2, s4, -, -, -, -, -, -, rs, -, -, -, u, -⟩ := FH.HX.A_1_proof
  have : ∀ r, IsRoot r → r = rs := by
    rintro r ⟨r1, r2, d', hd', v1, v2, v3, v4, k1, k2, k3, k4, e⟩
    obtain ⟨e2, e4, c, hc, hv⟩ := phase hd hd' s2 s4
    exact u r r1 r2 ⟨v1, v2, v3, v4, sec_tr e2 e4 hc hv k1, sec_tr e2 e4 hc hv k2, sec_tr e2 e4 hc hv k3, sec_tr e2 e4 hc hv k4, e⟩
  rw [this r h, this r' h']
theorem uniqueRoot : ∃! r, IsRoot r := by
  obtain ⟨r, h⟩ := FH.HX.exists_root; exact ⟨r, h, fun _ h' => root_unique h' h⟩

/-- the form to quote: the root exists, is unique, and Theorem 0.1 holds at it -/
def Full : Prop := (∃! r, IsRoot r) ∧ Theorem_0_1
theorem full_of (h : Theorem_0_1) : Full := ⟨uniqueRoot, h⟩
#print axioms uniqueRoot
#print axioms full_of
end FH.S0

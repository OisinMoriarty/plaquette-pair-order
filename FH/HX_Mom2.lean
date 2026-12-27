/-
FH.HX_Mom2: kernel evaluation for the displacements with maximum norm 1, 2, 3 (see HX_Mom), and the polynomial identity that defines `wc`.
-/
import FH.HX_Mom

set_option maxRecDepth 100000
noncomputable section
namespace FH.HX
theorem row1 : row 1 = true := by decide +kernel
theorem row2 : row 2 = true := by decide +kernel
theorem row3 : row 3 = true := by decide +kernel

/-! ## the identity for `wc` -/
def ad1 (l : List ℤ) : List ℤ → List ℤ := List.rec (fun m => m) (fun a l ih m => List.rec (a::l) (fun b m _ => (a+b)::ih m) m) l
def ad2 (P : List (List ℤ)) : List (List ℤ) → List (List ℤ) := List.rec (fun m => m) (fun a l ih m => List.rec (a::l) (fun b m _ => ad1 a b::ih m) m) P
def sc2 (c : ℤ) (P : List (List ℤ)) : List (List ℤ) := P.map fun l => l.map fun x => c * x
/-- `∑ t_k g^{2k} P` -/
def cmb (P : List (List ℤ)) (t : List ℤ) : List (List ℤ) := List.rec [] (fun c _ r => ad2 (sc2 c P) ([]::[]::r)) t
def zt (u : List ℤ) : List (List ℤ) := List.rec [] (fun c _ r => [0, -(2^24 * c)]::[0, -(2^24 * c)]::r) u
def tk : List ℤ := [65536, -32768, -8192, -4096, -2560, -1792, -1344, -1056, -858]
def uk : List ℤ := [65536, 32768, 24576, 20480, 17920, 16128, 14784, 13728, 12870]
theorem wc_eq : wc = ad2 (cmb hc tk) (zt uk) := by decide +kernel
lemma ph_ad (z : ℝ) (l : List ℤ) : ∀ m, ph (ad1 l m) z = ph l z + ph m z := by
  induction l with
  | nil => intro m; show ph m z = 0 + _; ring
  | cons a l ih =>
    intro m; cases m with
    | nil => show ph (a::l) z = _ + 0; ring
    | cons b m =>
      show ((a+b : ℤ):ℝ) + z * ph (ad1 l m) z = ((a:ℝ) + z * ph l z) + (b + z * ph m z)
      rw [ih]; push_cast; ring
lemma pe_ad (g z : ℝ) (P : List (List ℤ)) : ∀ Q, pe (ad2 P Q) g z = pe P g z + pe Q g z := by
  induction P with
  | nil => intro m; show pe m g z = 0 + _; ring
  | cons a l ih =>
    intro m; cases m with
    | nil => show pe (a::l) g z = _ + 0; ring
    | cons b m =>
      show ph (ad1 a b) z + g * pe (ad2 l m) g z = (ph a z + g * pe l g z) + (ph b z + g * pe m g z)
      rw [ih, ph_ad]; ring
lemma ph_sc (c : ℤ) (z : ℝ) (l : List ℤ) : ph (l.map fun x => c * x) z = c * ph l z := by
  induction l with
  | nil => show (0:ℝ) = c * 0; ring
  | cons a l ih => show ((c*a : ℤ):ℝ) + z * ph (l.map _) z = c * ((a:ℝ) + z * ph l z); rw [ih]; push_cast; ring
lemma pe_sc (c : ℤ) (g z : ℝ) (P : List (List ℤ)) : pe (sc2 c P) g z = c * pe P g z := by
  induction P with
  | nil => show (0:ℝ) = c * 0; ring
  | cons a l ih => show ph (a.map _) z + g * pe (sc2 c l) g z = c * (ph a z + g * pe l g z); rw [ih, ph_sc]; ring
lemma pe_cmb (P : List (List ℤ)) (g z : ℝ) (t : List ℤ) : pe (cmb P t) g z = pe P g z * ph t (g^2) := by
  induction t with
  | nil => show (0:ℝ) = _ * 0; ring
  | cons c t ih =>
    show pe (ad2 (sc2 c P) ([]::[]::cmb P t)) g z = pe P g z * ((c:ℝ) + g^2 * ph t (g^2))
    rw [pe_ad, pe_sc]; show _ + ((0:ℝ) + g * (0 + g * pe (cmb P t) g z)) = _; rw [ih]; ring
lemma pe_zt (g z : ℝ) (u : List ℤ) : pe (zt u) g z = -(2^24 * z * (1 + g) * ph u (g^2)) := by
  induction u with
  | nil => show (0:ℝ) = -(_ * 0); ring
  | cons c t ih =>
    show ((0:ℤ):ℝ) + z * (((-(2^24*c) : ℤ):ℝ) + z * 0) + g * (((0:ℤ):ℝ) + z * (((-(2^24*c) : ℤ):ℝ) + z * 0) + g * pe (zt t) g z) = -(2^24 * z * (1 + g) * ((c:ℝ) + g^2 * ph t (g^2)))
    rw [ih]; push_cast; ring
theorem pe_wc (g z : ℝ) : pe wc g z = pe hc g z * ph tk (g^2) - 2^24 * z * (1 + g) * ph uk (g^2) := by
  rw [wc_eq, pe_ad, pe_cmb, pe_zt]; ring
end FH.HX

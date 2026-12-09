import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.FieldTheory.Minpoly.Basic

abbrev PonciniB2.K := RatFunc ℂ

noncomputable def PonciniB2.beta : PonciniB2.K := RatFunc.X

/-- The defining relations (4.6)–(4.8) on the free associative algebra.
The index of the paper's generator e_i is i - 1. -/
inductive PonciniB2.Rel (n : ℕ) :
    FreeAlgebra PonciniB2.K (Fin (n - 1)) →
    FreeAlgebra PonciniB2.K (Fin (n - 1)) → Prop
  | square (i : Fin (n - 1)) :
      Rel n (FreeAlgebra.ι PonciniB2.K i ^ 2)
        (PonciniB2.beta • FreeAlgebra.ι PonciniB2.K i)
  | adjacent (i j : Fin (n - 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
      Rel n (FreeAlgebra.ι PonciniB2.K i * FreeAlgebra.ι PonciniB2.K j *
        FreeAlgebra.ι PonciniB2.K i) (FreeAlgebra.ι PonciniB2.K i)
  | distant (i j : Fin (n - 1)) (h : i.val + 1 < j.val ∨ j.val + 1 < i.val) :
      Rel n (FreeAlgebra.ι PonciniB2.K i * FreeAlgebra.ι PonciniB2.K j)
        (FreeAlgebra.ι PonciniB2.K j * FreeAlgebra.ι PonciniB2.K i)

abbrev PonciniB2.TL (n : ℕ) := RingQuot (PonciniB2.Rel n)

noncomputable def PonciniB2.generator (n i : ℕ) : PonciniB2.TL n :=
  if hi : i < n - 1 then
    RingQuot.mkAlgHom PonciniB2.K (PonciniB2.Rel n) (FreeAlgebra.ι PonciniB2.K ⟨i, hi⟩)
  else 0

/-- The tangle (4.41) on columns j + 1 through n - k. Start with the
cup–cap on the first two columns and attach the remaining pairs of R-boxes. -/
noncomputable def PonciniB2.segment (n j k : ℕ) (u : PonciniB2.K) : PonciniB2.TL n :=
  (List.range (n - 2 - j - k)).foldl
    (fun inner t =>
      let box : PonciniB2.TL n := 1 + u • PonciniB2.generator n (j + 1 + t)
      box * inner * box)
    (PonciniB2.generator n j)

/-- Proposition 4.12, equation (4.74), at u = -2 / β with its given normalization. -/
noncomputable def PonciniB2.hamiltonian (n : ℕ) : PonciniB2.TL n :=
  let u : PonciniB2.K := -2 / PonciniB2.beta
  (u ^ (n - 2))⁻¹ •
    ∑ j : Fin (n - 1), ∑ k : Fin (n - 1 - j.val),
      u ^ (2 * k.val) • PonciniB2.segment n j.val k.val u

/-- Conjecture B.2, equation (B.22). Only terms below the displayed powers
of β are left unspecified in the coefficient of h^(c_n - 1). -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let c := n.choose (n / 2)
    let m := minpoly PonciniB2.K (PonciniB2.hamiltonian n)
    m.natDegree = c ∧
      ∃ r : Polynomial ℂ, r.degree < (↑(n - 3) : WithBot ℕ) ∧
        m.coeff (c - 1) =
          -((-1 : PonciniB2.K) ^ n) * ((n / 2 : ℕ) : PonciniB2.K) *
            (((n - 1).choose ((n - 1) / 2) : ℕ) : PonciniB2.K) / 2 ^ (n - 2) *
            algebraMap (Polynomial ℂ) PonciniB2.K
              (Polynomial.X ^ (n - 1) +
                Polynomial.C (4 * ((n - 2 : ℕ) : ℂ) / ((n - 1 : ℕ) : ℂ)) *
                  Polynomial.X ^ (n - 3) + r)

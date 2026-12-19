import Target
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

open Polynomial

private noncomputable def bval : PonciniB2.K := PonciniB2.beta

private lemma bval_ne_zero : bval ≠ 0 := by
  change (RatFunc.X : RatFunc ℂ) ≠ 0
  exact RatFunc.X_ne_zero

private lemma poly_to_ratfunc_ne_zero (p : Polynomial ℂ) (hp : p ≠ 0) :
    algebraMap (Polynomial ℂ) PonciniB2.K p ≠ 0 := by
  intro h
  exact hp (RatFunc.algebraMap_injective ℂ (by simpa using h))

private lemma rat_poly_ne_zero_of_eval (p : Polynomial ℂ) (z : ℂ) (hz : p.eval z ≠ 0) :
    algebraMap (Polynomial ℂ) PonciniB2.K p ≠ 0 := by
  apply poly_to_ratfunc_ne_zero
  intro hp
  rw [hp, Polynomial.eval_zero] at hz
  exact hz rfl

private lemma ratfunc_ne_zero_of_clear (val : PonciniB2.K) (denom : PonciniB2.K) (p : Polynomial ℂ)
    (z : ℂ) (heq : val * denom = algebraMap (Polynomial ℂ) PonciniB2.K p) (hz : p.eval z ≠ 0) :
    val ≠ 0 := by
  intro hv
  rw [hv, zero_mul] at heq
  exact rat_poly_ne_zero_of_eval p z hz heq.symm

private lemma liftTL4 {R : Type} [Ring R] [Algebra PonciniB2.K R]
    (g : Fin 3 → R)
    (hsq : ∀ i : Fin 3, g i ^ 2 = bval • g i)
    (hadj : ∀ i j : Fin 3, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → g i * g j * g i = g i)
    (hdist : ∀ i j : Fin 3, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → g i * g j = g j * g i) :
    ∃ φ : PonciniB2.TL 4 →ₐ[PonciniB2.K] R,
      ∀ i : Fin 3, φ (PonciniB2.generator 4 i.val) = g i := by
  let f : FreeAlgebra PonciniB2.K (Fin 3) →ₐ[PonciniB2.K] R := FreeAlgebra.lift PonciniB2.K g
  have hrel : ∀ a b, PonciniB2.Rel 4 a b → f a = f b := by
    intro a b hab
    cases hab with
    | square i =>
      simp [f, hsq i, bval]
    | adjacent i j h =>
      simp [f, hadj i j h]
    | distant i j h =>
      simp [f, hdist i j h]
  refine ⟨RingQuot.liftAlgHom PonciniB2.K ⟨f, hrel⟩, ?_⟩
  intro i
  simp [PonciniB2.generator, i.isLt, f]

private lemma map_hamiltonian4 {R : Type} [Ring R] [Algebra PonciniB2.K R]
    (φ : PonciniB2.TL 4 →ₐ[PonciniB2.K] R) (e0 e1 e2 : R)
    (h0 : φ (PonciniB2.generator 4 0) = e0)
    (h1 : φ (PonciniB2.generator 4 1) = e1)
    (h2 : φ (PonciniB2.generator 4 2) = e2) :
    φ (PonciniB2.hamiltonian 4) =
      let u : PonciniB2.K := -2 / bval
      let b1 : R := 1 + u • e1
      let b2 : R := 1 + u • e2
      (u ^ 2)⁻¹ •
        ((b2 * (b1 * e0 * b1) * b2 + u ^ 2 • (b1 * e0 * b1) + u ^ 4 • e0) +
         (b2 * e1 * b2 + u ^ 2 • e1) +
         e2) := by
  have hseg00 : φ (PonciniB2.segment 4 0 0 (-2 / bval)) =
      (1 + (-2 / bval) • e2) * ((1 + (-2 / bval) • e1) * e0 * (1 + (-2 / bval) • e1)) *
        (1 + (-2 / bval) • e2) := by
    simp [PonciniB2.segment, List.range_succ, h0, h1, h2]
  have hseg01 : φ (PonciniB2.segment 4 0 1 (-2 / bval)) =
      (1 + (-2 / bval) • e1) * e0 * (1 + (-2 / bval) • e1) := by
    simp [PonciniB2.segment, List.range_succ, h0, h1]
  have hseg02 : φ (PonciniB2.segment 4 0 2 (-2 / bval)) = e0 := by
    simp [PonciniB2.segment, h0]
  have hseg10 : φ (PonciniB2.segment 4 1 0 (-2 / bval)) =
      (1 + (-2 / bval) • e2) * e1 * (1 + (-2 / bval) • e2) := by
    simp [PonciniB2.segment, List.range_succ, h1, h2]
  have hseg11 : φ (PonciniB2.segment 4 1 1 (-2 / bval)) = e1 := by
    simp [PonciniB2.segment, h1]
  have hseg20 : φ (PonciniB2.segment 4 2 0 (-2 / bval)) = e2 := by
    simp [PonciniB2.segment, h2]
  dsimp only [PonciniB2.hamiltonian]
  rw [map_smul, map_sum, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.reduceSub,
    Fin.sum_univ_three, Fin.sum_univ_two, Fin.sum_univ_one, map_add, map_smul,
    mul_zero, mul_one, pow_zero, one_smul]
  change ((-2 / bval) ^ 2)⁻¹ •
      ((φ (PonciniB2.segment 4 0 0 (-2 / bval)) +
          (-2 / bval) ^ 2 • φ (PonciniB2.segment 4 0 1 (-2 / bval)) +
        (-2 / bval) ^ 4 • φ (PonciniB2.segment 4 0 2 (-2 / bval))) +
      (φ (PonciniB2.segment 4 1 0 (-2 / bval)) +
        (-2 / bval) ^ 2 • φ (PonciniB2.segment 4 1 1 (-2 / bval))) +
      φ (PonciniB2.segment 4 2 0 (-2 / bval))) = _
  rw [hseg00, hseg01, hseg02, hseg10, hseg11, hseg20]

private lemma aeval_zero_of_hom {R : Type} [Ring R] [Algebra PonciniB2.K R]
    (φ : PonciniB2.TL 4 →ₐ[PonciniB2.K] R) (p : Polynomial PonciniB2.K)
    (hp : Polynomial.aeval (PonciniB2.hamiltonian 4) p = 0) :
    Polynomial.aeval (φ (PonciniB2.hamiltonian 4)) p = 0 := by
  have h := Polynomial.aeval_algHom_apply φ (PonciniB2.hamiltonian 4) p
  rw [h, hp, map_zero]

private lemma dvd_of_matrix2_annihilate (A : Matrix (Fin 2) (Fin 2) PonciniB2.K)
    (q m : Polynomial PonciniB2.K)
    (hqm : q.Monic) (hqd : q.natDegree = 2)
    (hAq : Polynomial.aeval A q = 0)
    (hAm : Polynomial.aeval A m = 0)
    (hA01 : A 0 1 ≠ 0) : q ∣ m := by
  rw [← Polynomial.modByMonic_eq_zero_iff_dvd hqm]
  set r := m %ₘ q
  have hdeg : r.degree < q.degree := Polynomial.degree_modByMonic_lt m hqm
  have hnd : r.natDegree < 2 := by
    by_cases hr0 : r = 0
    · simp [hr0]
    · have hqd' : q.degree = (2 : ℕ) := by rw [Polynomial.degree_eq_natDegree hqm.ne_zero, hqd]
      rw [Polynomial.degree_eq_natDegree hr0, hqd'] at hdeg
      exact WithBot.coe_lt_coe.mp hdeg
  have hr_eq : r = Polynomial.C (r.coeff 1) * Polynomial.X + Polynomial.C (r.coeff 0) := by
    ext k
    match k with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      have hk : r.natDegree < n + 2 := by omega
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
  have hAr : Polynomial.aeval A r = 0 := by
    have hdiv := Polynomial.modByMonic_add_div m q
    have h1 : Polynomial.aeval A (r + q * (m /ₘ q)) = Polynomial.aeval A m := by rw [hdiv]
    rw [map_add, map_mul, hAq, zero_mul, add_zero, hAm] at h1
    exact h1
  rw [hr_eq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_C] at hAr
  have hc1 : r.coeff 1 = 0 := by
    have h := congr_fun (congr_fun hAr 0) 1
    simp [Algebra.algebraMap_eq_smul_one] at h
    exact h.resolve_right hA01
  have hc0 : r.coeff 0 = 0 := by
    have h := congr_fun (congr_fun hAr 0) 0
    simp [hc1, Algebra.algebraMap_eq_smul_one] at h
    exact h
  rw [hr_eq, hc1, hc0]
  simp

private lemma isCoprime_X_sub_C_of_eval_ne_zero (a : PonciniB2.K) (p : Polynomial PonciniB2.K)
    (hp : p.eval a ≠ 0) : IsCoprime (Polynomial.X - Polynomial.C a) p := by
  have hdiv := Polynomial.modByMonic_add_div p (Polynomial.X - Polynomial.C a)
  rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at hdiv
  refine ⟨-(Polynomial.C (p.eval a)⁻¹ * (p /ₘ (Polynomial.X - Polynomial.C a))),
    Polynomial.C (p.eval a)⁻¹, ?_⟩
  have h1 : Polynomial.C (p.eval a) =
      p - (Polynomial.X - Polynomial.C a) * (p /ₘ (Polynomial.X - Polynomial.C a)) := by
    linear_combination hdiv
  calc
    -(Polynomial.C (p.eval a)⁻¹ * (p /ₘ (Polynomial.X - Polynomial.C a))) * (Polynomial.X - Polynomial.C a) +
        Polynomial.C (p.eval a)⁻¹ * p
      = Polynomial.C (p.eval a)⁻¹ *
          (p - (Polynomial.X - Polynomial.C a) * (p /ₘ (Polynomial.X - Polynomial.C a))) := by ring
    _ = Polynomial.C (p.eval a)⁻¹ * Polynomial.C (p.eval a) := by rw [← h1]
    _ = Polynomial.C ((p.eval a)⁻¹ * p.eval a) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ hp, map_one]

private lemma isCoprime_X_of_eval_zero_ne_zero (p : Polynomial PonciniB2.K)
    (hp : p.eval 0 ≠ 0) : IsCoprime Polynomial.X p := by
  simpa using isCoprime_X_sub_C_of_eval_ne_zero 0 p hp

private noncomputable def lam1 : PonciniB2.K := (bval ^ 4 + 16) / (4 * bval)
private noncomputable def dA2 : PonciniB2.K := bval ^ 3 / 4 + bval
private noncomputable def cA2 : PonciniB2.K := (16 - bval ^ 4) / (4 * bval ^ 2)

private noncomputable def A2 : Matrix (Fin 2) (Fin 2) PonciniB2.K :=
  !![dA2, cA2; 2 * cA2, dA2]

private noncomputable def q2 : Polynomial PonciniB2.K :=
  Polynomial.X ^ 2 - Polynomial.C (2 * dA2) * Polynomial.X + Polynomial.C (dA2 ^ 2 - 2 * cA2 ^ 2)

private noncomputable def H0Mat : Matrix (Fin 2) (Fin 2) PonciniB2.K :=
  !![(bval ^ 4 + 8) / (2 * bval), bval ^ 2 / 2 - 4 + 8 / bval ^ 2;
     bval ^ 2 / 4 - 2 + 4 / bval ^ 2, bval * (bval ^ 2 + 8) / 4]

private noncomputable def trH0 : PonciniB2.K := 3 * bval ^ 3 / 4 + 2 * bval + 4 / bval
private noncomputable def detH0 : PonciniB2.K :=
  bval ^ 6 / 8 + 7 * bval ^ 4 / 8 + 3 * bval ^ 2 - 4 + 32 / bval ^ 2 - 32 / bval ^ 4

private noncomputable def p0 : Polynomial PonciniB2.K :=
  Polynomial.X ^ 2 - Polynomial.C trH0 * Polynomial.X + Polynomial.C detH0

private lemma aeval_A2_q2 : Polynomial.aeval A2 q2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [q2, A2, sq, Algebra.algebraMap_eq_smul_one] <;> ring

private lemma aeval_H0_p0 : Polynomial.aeval H0Mat p0 = 0 := by
  have hb : bval ≠ 0 := bval_ne_zero
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [p0, H0Mat, trH0, detH0, sq, Matrix.mul_apply, Fin.sum_univ_two,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply] <;>
    field_simp [hb] <;> ring

private lemma W44_X_dvd (m : Polynomial PonciniB2.K)
    (hm : Polynomial.aeval (PonciniB2.hamiltonian 4) m = 0) : Polynomial.X ∣ m := by
  obtain ⟨φ, hφ⟩ := liftTL4 (fun _ : Fin 3 => (0 : PonciniB2.K))
    (by intro i; simp)
    (by intro i j _; simp)
    (by intro i j _; simp)
  have hH : φ (PonciniB2.hamiltonian 4) = 0 := by
    rw [map_hamiltonian4 φ 0 0 0 (hφ 0) (hφ 1) (hφ 2)]
    simp
  have h0 := aeval_zero_of_hom φ m hm
  rw [hH] at h0
  exact Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.aeval_def, Polynomial.eval₂_at_zero] using h0)

private noncomputable def g2 (i : Fin 3) : Matrix (Fin 3) (Fin 3) PonciniB2.K :=
  match i with
  | ⟨0, _⟩ => !![bval, 1, 0; 0, 0, 0; 0, 0, 0]
  | ⟨1, _⟩ => !![0, 0, 0; 1, bval, 1; 0, 0, 0]
  | ⟨2, _⟩ => !![0, 0, 0; 0, 0, 0; 0, 1, bval]

private noncomputable def H2Mat : Matrix (Fin 3) (Fin 3) PonciniB2.K :=
  !![bval ^ 3 / 4 + bval / 2 + 2 / bval, (16 - bval ^ 4) / (4 * bval ^ 2), bval / 2 - 2 / bval;
     (16 - bval ^ 4) / (4 * bval ^ 2), bval ^ 3 / 4 + bval, (16 - bval ^ 4) / (4 * bval ^ 2);
     bval / 2 - 2 / bval, (16 - bval ^ 4) / (4 * bval ^ 2), bval ^ 3 / 4 + bval / 2 + 2 / bval]

private lemma W42_hom :
    ∃ φ : PonciniB2.TL 4 →ₐ[PonciniB2.K] Matrix (Fin 3) (Fin 3) PonciniB2.K,
      φ (PonciniB2.hamiltonian 4) = H2Mat := by
  have hsq : ∀ i : Fin 3, g2 i ^ 2 = bval • g2 i := by
    intro i
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [g2, sq, Matrix.mul_apply, Fin.sum_univ_three]
  have hadj : ∀ i j : Fin 3, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → g2 i * g2 j * g2 i = g2 i := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;>
      ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [g2, Matrix.mul_apply, Fin.sum_univ_three]
  have hdist : ∀ i j : Fin 3, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → g2 i * g2 j = g2 j * g2 i := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;>
      ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [g2, Matrix.mul_apply, Fin.sum_univ_three]
  obtain ⟨φ, hφ⟩ := liftTL4 g2 hsq hadj hdist
  refine ⟨φ, ?_⟩
  rw [map_hamiltonian4 φ (g2 0) (g2 1) (g2 2) (hφ 0) (hφ 1) (hφ 2)]
  have hb : bval ≠ 0 := bval_ne_zero
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [g2, H2Mat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;>
    field_simp [hb] <;> ring

private lemma W42_dvds (m : Polynomial PonciniB2.K)
    (hm : Polynomial.aeval (PonciniB2.hamiltonian 4) m = 0) :
    (Polynomial.X - Polynomial.C lam1) ∣ m ∧ q2 ∣ m := by
  obtain ⟨φ, hφ⟩ := W42_hom
  have hH2m : Polynomial.aeval H2Mat m = 0 := by
    rw [← hφ]
    exact aeval_zero_of_hom φ m hm
  have hb : bval ≠ 0 := bval_ne_zero
  have hw1 : ∀ p : Polynomial PonciniB2.K,
      (Polynomial.aeval H2Mat p).mulVec ![1, 0, -1] = (p.eval lam1) • ![1, 0, -1] := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp [map_add, Matrix.add_mulVec, hp, hq, add_smul]
    | monomial n a =>
      have hHpow : ∀ k : ℕ, (H2Mat ^ k).mulVec ![1, 0, -1] = (lam1 ^ k) • ![1, 0, -1] := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, pow_succ', mul_comm lam1, mul_smul]
          congr 1
          ext i
          fin_cases i <;> simp [H2Mat, lam1, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
            field_simp [hb] <;> ring
      simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        hHpow n, mul_smul]
  have hdvd1 : (Polynomial.X - Polynomial.C lam1) ∣ m := by
    rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
    have h := hw1 m
    rw [hH2m, Matrix.zero_mulVec] at h
    have h0 := congr_fun h 0
    simpa using h0.symm
  have hsub : ∀ p : Polynomial PonciniB2.K,
      (Polynomial.aeval H2Mat p).mulVec ![1, 0, 1] =
        (Polynomial.aeval A2 p 0 0) • ![1, 0, 1] + (Polynomial.aeval A2 p 1 0) • ![0, 1, 0] ∧
      (Polynomial.aeval H2Mat p).mulVec ![0, 1, 0] =
        (Polynomial.aeval A2 p 0 1) • ![1, 0, 1] + (Polynomial.aeval A2 p 1 1) • ![0, 1, 0] := by
    have hstep0 : H2Mat.mulVec ![1, 0, 1] = (A2 0 0) • ![1, 0, 1] + (A2 1 0) • ![0, 1, 0] := by
      ext i
      fin_cases i <;> simp [H2Mat, A2, dA2, cA2, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        field_simp [hb] <;> ring
    have hstep1 : H2Mat.mulVec ![0, 1, 0] = (A2 0 1) • ![1, 0, 1] + (A2 1 1) • ![0, 1, 0] := by
      ext i
      fin_cases i <;> simp [H2Mat, A2, dA2, cA2, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hpow : ∀ k : ℕ,
        (H2Mat ^ k).mulVec ![1, 0, 1] =
          ((A2 ^ k) 0 0) • ![1, 0, 1] + ((A2 ^ k) 1 0) • ![0, 1, 0] ∧
        (H2Mat ^ k).mulVec ![0, 1, 0] =
          ((A2 ^ k) 0 1) • ![1, 0, 1] + ((A2 ^ k) 1 1) • ![0, 1, 0] := by
      intro k
      induction k with
      | zero =>
        constructor <;> ext i <;> fin_cases i <;> simp
      | succ k ih =>
        constructor
        · rw [pow_succ', ← Matrix.mulVec_mulVec, ih.1, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hstep0, hstep1]
          ext i
          fin_cases i <;> simp [pow_succ', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
        · rw [pow_succ', ← Matrix.mulVec_mulVec, ih.2, Matrix.mulVec_add, Matrix.mulVec_smul,
            Matrix.mulVec_smul, hstep0, hstep1]
          ext i
          fin_cases i <;> simp [pow_succ', Matrix.mul_apply, Fin.sum_univ_two] <;> ring
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      constructor
      · simp [map_add, Matrix.add_mulVec, hp.1, hq.1]
      · simp [map_add, Matrix.add_mulVec, hp.2, hq.2]
    | monomial n a =>
      constructor
      · simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
          (hpow n).1, mul_smul]
      · simp [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
          (hpow n).2, mul_smul]
  have hA2m : Polynomial.aeval A2 m = 0 := by
    have ⟨h0, h1⟩ := hsub m
    rw [hH2m, Matrix.zero_mulVec] at h0 h1
    ext i j
    fin_cases i <;> fin_cases j
    · simpa using (congr_fun h0 0).symm
    · simpa using (congr_fun h1 0).symm
    · simpa using (congr_fun h0 1).symm
    · simpa using (congr_fun h1 1).symm
  have hA2_01 : A2 0 1 ≠ 0 := by
    simp only [A2, cA2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hnum : (16 - bval ^ 4 : PonciniB2.K) ≠ 0 := by
      have heq : (16 - bval ^ 4 : PonciniB2.K) =
          algebraMap (Polynomial ℂ) PonciniB2.K (16 - Polynomial.X ^ 4) := by
        simp [bval, PonciniB2.beta, RatFunc.algebraMap_X, map_ofNat]
      rw [heq]
      exact rat_poly_ne_zero_of_eval _ 1 (by norm_num)
    exact div_ne_zero hnum (mul_ne_zero (by norm_num) (pow_ne_zero 2 hb))
  have hq2m : q2.Monic := by
    have : q2 = Polynomial.X ^ 2 + (-Polynomial.C (2 * dA2) * Polynomial.X + Polynomial.C (dA2 ^ 2 - 2 * cA2 ^ 2)) := by
      simp [q2]; ring
    rw [this]
    apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
    compute_degree!
  have hq2d : q2.natDegree = 2 := by
    have : q2 = Polynomial.X ^ 2 + (-Polynomial.C (2 * dA2) * Polynomial.X + Polynomial.C (dA2 ^ 2 - 2 * cA2 ^ 2)) := by
      simp [q2]; ring
    rw [this]
    compute_degree!
  exact ⟨hdvd1, dvd_of_matrix2_annihilate A2 q2 m hq2m hq2d aeval_A2_q2 hA2m hA2_01⟩

private noncomputable def g0 (i : Fin 3) : Matrix (Fin 2) (Fin 2) PonciniB2.K :=
  match i with
  | ⟨0, _⟩ => !![bval, 1; 0, 0]
  | ⟨1, _⟩ => !![0, 0; 1, bval]
  | ⟨2, _⟩ => !![bval, 1; 0, 0]

private lemma W40_p0_dvd (m : Polynomial PonciniB2.K)
    (hm : Polynomial.aeval (PonciniB2.hamiltonian 4) m = 0) : p0 ∣ m := by
  have hsq : ∀ i : Fin 3, g0 i ^ 2 = bval • g0 i := by
    intro i
    fin_cases i <;> ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [g0, sq, Matrix.mul_apply, Fin.sum_univ_two]
  have hadj : ∀ i j : Fin 3, (i.val + 1 = j.val ∨ j.val + 1 = i.val) → g0 i * g0 j * g0 i = g0 i := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;>
      ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [g0, Matrix.mul_apply, Fin.sum_univ_two]
  have hdist : ∀ i j : Fin 3, (i.val + 1 < j.val ∨ j.val + 1 < i.val) → g0 i * g0 j = g0 j * g0 i := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp at h <;>
      ext r c <;> fin_cases r <;> fin_cases c <;>
      simp [g0, Matrix.mul_apply, Fin.sum_univ_two]
  obtain ⟨φ, hφ⟩ := liftTL4 g0 hsq hadj hdist
  have hH0 : φ (PonciniB2.hamiltonian 4) = H0Mat := by
    rw [map_hamiltonian4 φ (g0 0) (g0 1) (g0 2) (hφ 0) (hφ 1) (hφ 2)]
    have hb : bval ≠ 0 := bval_ne_zero
    ext r c
    fin_cases r <;> fin_cases c <;>
      simp [g0, H0Mat, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply] <;>
      field_simp [hb] <;> ring
  have hH0m : Polynomial.aeval H0Mat m = 0 := by
    rw [← hH0]
    exact aeval_zero_of_hom φ m hm
  have hb : bval ≠ 0 := bval_ne_zero
  have hH0_01 : H0Mat 0 1 ≠ 0 := by
    simp only [H0Mat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    apply ratfunc_ne_zero_of_clear (bval ^ 2 / 2 - 4 + 8 / bval ^ 2) (2 * bval ^ 2)
      (Polynomial.X ^ 4 - 8 * Polynomial.X ^ 2 + 16) 1
    · simp only [bval, PonciniB2.beta, map_add, map_sub, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X]; field_simp [RatFunc.X_ne_zero]; ring
    · norm_num
  have hp0m : p0.Monic := by
    have : p0 = Polynomial.X ^ 2 + (-Polynomial.C trH0 * Polynomial.X + Polynomial.C detH0) := by
      simp [p0]; ring
    rw [this]
    apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2)
    compute_degree!
  have hp0d : p0.natDegree = 2 := by
    have : p0 = Polynomial.X ^ 2 + (-Polynomial.C trH0 * Polynomial.X + Polynomial.C detH0) := by
      simp [p0]; ring
    rw [this]
    compute_degree!
  exact dvd_of_matrix2_annihilate H0Mat p0 m hp0m hp0d aeval_H0_p0 hH0m hH0_01

private lemma coprime_q2_p0 : IsCoprime q2 p0 := by
  have hb : bval ≠ 0 := bval_ne_zero
  set a : PonciniB2.K := trH0 - 2 * dA2
  set b : PonciniB2.K := (dA2 ^ 2 - 2 * cA2 ^ 2) - detH0
  have ha_eq : a = lam1 := by
    simp only [a, trH0, dA2, lam1]
    field_simp [hb]; ring
  have ha_ne : a ≠ 0 := by
    rw [ha_eq]
    apply ratfunc_ne_zero_of_clear lam1 (4 * bval) (Polynomial.X ^ 4 + 16) 2
    · simp only [lam1, bval, PonciniB2.beta, map_add, map_pow, map_ofNat, RatFunc.algebraMap_X]; field_simp [RatFunc.X_ne_zero]
    · norm_num
  have hdiff : q2 - p0 = Polynomial.C a * (Polynomial.X - Polynomial.C (-b / a)) := by
    have hba : a * (-b / a) = -b := by field_simp [ha_ne]
    have hrhs : Polynomial.C a * (Polynomial.X - Polynomial.C (-b / a)) =
        Polynomial.C a * Polynomial.X + Polynomial.C b := by
      rw [mul_sub, ← map_mul, hba, map_neg, sub_neg_eq_add]
    rw [hrhs]
    simp only [q2, p0, a, b, map_sub]
    ring
  have hcop_lin : IsCoprime (Polynomial.X - Polynomial.C (-b / a)) p0 := by
    apply isCoprime_X_sub_C_of_eval_ne_zero
    apply ratfunc_ne_zero_of_clear (p0.eval (-b / a)) (16 * bval ^ 4 * (bval ^ 4 + 16) ^ 2)
      (-2 * Polynomial.X ^ 16 + 16 * Polynomial.X ^ 14 + 128 * Polynomial.X ^ 12 -
       1280 * Polynomial.X ^ 10 - 1024 * Polynomial.X ^ 8 + 53248 * Polynomial.X ^ 6 -
       196608 * Polynomial.X ^ 4 + 262144 * Polynomial.X ^ 2 - 131072) 2
    · have h16 : (bval : PonciniB2.K) ^ 4 + 16 ≠ 0 := by
        have : (bval : PonciniB2.K) ^ 4 + 16 =
            algebraMap (Polynomial ℂ) PonciniB2.K (Polynomial.X ^ 4 + 16) := by
          simp [bval, PonciniB2.beta, RatFunc.algebraMap_X, map_ofNat]
        rw [this]
        exact rat_poly_ne_zero_of_eval _ 2 (by norm_num)
      simp only [p0, a, b, trH0, detH0, dA2, cA2, Polynomial.eval_add, Polynomial.eval_sub,
        Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      have hsub16 : (3 * bval ^ 3 / 4 + 2 * bval + 4 / bval) - 2 * (bval ^ 3 / 4 + bval) =
          (bval ^ 4 + 16) / (4 * bval) := by
        field_simp [hb]; ring
      rw [hsub16]
      field_simp [hb, h16]
      simp only [bval, PonciniB2.beta, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        RatFunc.algebraMap_X]
      ring
    · norm_num
  have hcop_ca : IsCoprime (Polynomial.C a * (Polynomial.X - Polynomial.C (-b / a))) p0 := by
    obtain ⟨u, v, huv⟩ := hcop_lin
    refine ⟨Polynomial.C a⁻¹ * u, v, ?_⟩
    calc
      Polynomial.C a⁻¹ * u * (Polynomial.C a * (Polynomial.X - Polynomial.C (-b / a))) + v * p0
        = (Polynomial.C a⁻¹ * Polynomial.C a) * (u * (Polynomial.X - Polynomial.C (-b / a))) + v * p0 := by ring
      _ = Polynomial.C (a⁻¹ * a) * (u * (Polynomial.X - Polynomial.C (-b / a))) + v * p0 := by rw [← map_mul]
      _ = 1 := by rw [inv_mul_cancel₀ ha_ne, map_one, one_mul, huv]
  rw [← hdiff] at hcop_ca
  obtain ⟨u, v, huv⟩ := hcop_ca
  exact ⟨u, v - u, by linear_combination huv⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro htarget
  have h4 := htarget 4 (by norm_num)
  dsimp only at h4
  set m := minpoly PonciniB2.K (PonciniB2.hamiltonian 4)
  have hc4 : Nat.choose 4 (4 / 2) = 6 := by decide
  rw [hc4] at h4
  obtain ⟨hdeg, r, _, hcoeff⟩ := h4
  have hm_ne : m ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hint : IsIntegral PonciniB2.K (PonciniB2.hamiltonian 4) := by
    by_contra hni
    exact hm_ne (minpoly.eq_zero hni)
  have hm_monic : m.Monic := minpoly.monic hint
  have hm_aeval : Polynomial.aeval (PonciniB2.hamiltonian 4) m = 0 := minpoly.aeval PonciniB2.K _
  have hdvd_X : Polynomial.X ∣ m := W44_X_dvd m hm_aeval
  have ⟨hdvd_lam1, hdvd_q2⟩ := W42_dvds m hm_aeval
  have hdvd_p0 : p0 ∣ m := W40_p0_dvd m hm_aeval
  have hb : bval ≠ 0 := bval_ne_zero
  have hlam1_ne : lam1 ≠ 0 := by
    apply ratfunc_ne_zero_of_clear lam1 (4 * bval) (Polynomial.X ^ 4 + 16) 2
    · simp only [lam1, bval, PonciniB2.beta, map_add, map_pow, map_ofNat, RatFunc.algebraMap_X]; field_simp [RatFunc.X_ne_zero]
    · norm_num
  have hcop_X_lam1 : IsCoprime Polynomial.X (Polynomial.X - Polynomial.C lam1) := by
    apply isCoprime_X_of_eval_zero_ne_zero
    simp [hlam1_ne]
  have hcop_X_q2 : IsCoprime Polynomial.X q2 := by
    apply isCoprime_X_of_eval_zero_ne_zero
    apply ratfunc_ne_zero_of_clear (q2.eval 0) (16 * bval ^ 4)
      (Polynomial.X ^ 10 + 6 * Polynomial.X ^ 8 + 16 * Polynomial.X ^ 6 +
       64 * Polynomial.X ^ 4 - 512) 2
    · simp only [q2, dA2, cA2, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hb]
      simp only [bval, PonciniB2.beta, map_add, map_sub, map_mul, map_pow, map_ofNat,
        RatFunc.algebraMap_X]
      ring
    · norm_num
  have hcop_X_p0 : IsCoprime Polynomial.X p0 := by
    apply isCoprime_X_of_eval_zero_ne_zero
    apply ratfunc_ne_zero_of_clear (p0.eval 0) (8 * bval ^ 4)
      (Polynomial.X ^ 10 + 7 * Polynomial.X ^ 8 + 24 * Polynomial.X ^ 6 -
       32 * Polynomial.X ^ 4 + 256 * Polynomial.X ^ 2 - 256) 2
    · simp only [p0, detH0, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hb]
      simp only [bval, PonciniB2.beta, map_add, map_sub, map_mul, map_pow, map_ofNat,
        RatFunc.algebraMap_X]
      ring
    · norm_num
  have hcop_lam1_q2 : IsCoprime (Polynomial.X - Polynomial.C lam1) q2 := by
    apply isCoprime_X_sub_C_of_eval_ne_zero
    apply ratfunc_ne_zero_of_clear (q2.eval lam1) (16 * bval ^ 4)
      (-2 * Polynomial.X ^ 8 + 16 * Polynomial.X ^ 6 - 64 * Polynomial.X ^ 4 +
       256 * Polynomial.X ^ 2 - 512) 1
    · simp only [q2, lam1, dA2, cA2, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hb]
      simp only [bval, PonciniB2.beta, map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat,
        RatFunc.algebraMap_X]
      ring
    · norm_num
  have hcop_lam1_p0 : IsCoprime (Polynomial.X - Polynomial.C lam1) p0 := by
    apply isCoprime_X_sub_C_of_eval_ne_zero
    apply ratfunc_ne_zero_of_clear (p0.eval lam1) (16 * bval ^ 4)
      (6 * Polynomial.X ^ 8 + 16 * Polynomial.X ^ 6 - 192 * Polynomial.X ^ 4 +
       512 * Polynomial.X ^ 2 - 512) 2
    · simp only [p0, lam1, trH0, detH0, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      field_simp [hb]
      simp only [bval, PonciniB2.beta, map_add, map_sub, map_mul, map_pow, map_ofNat,
        RatFunc.algebraMap_X]
      ring
    · norm_num
  have hcop_q2_p0 : IsCoprime q2 p0 := coprime_q2_p0
  set P : Polynomial PonciniB2.K := Polynomial.X * (Polynomial.X - Polynomial.C lam1) * q2 * p0
  have hdvd_P : P ∣ m := by
    have h1 : Polynomial.X * (Polynomial.X - Polynomial.C lam1) ∣ m :=
      hcop_X_lam1.mul_dvd hdvd_X hdvd_lam1
    have h2 : Polynomial.X * (Polynomial.X - Polynomial.C lam1) * q2 ∣ m :=
      (hcop_X_q2.mul_left hcop_lam1_q2).mul_dvd h1 hdvd_q2
    exact ((hcop_X_p0.mul_left hcop_lam1_p0).mul_left hcop_q2_p0).mul_dvd h2 hdvd_p0
  have hq2m : q2.Monic := by
    have : q2 = Polynomial.X ^ 2 + (-Polynomial.C (2 * dA2) * Polynomial.X + Polynomial.C (dA2 ^ 2 - 2 * cA2 ^ 2)) := by
      simp [q2]; ring
    rw [this]; apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2); compute_degree!
  have hp0m : p0.Monic := by
    have : p0 = Polynomial.X ^ 2 + (-Polynomial.C trH0 * Polynomial.X + Polynomial.C detH0) := by
      simp [p0]; ring
    rw [this]; apply Polynomial.Monic.add_of_left (Polynomial.monic_X_pow 2); compute_degree!
  have hP_monic : P.Monic :=
    ((Polynomial.monic_X.mul (Polynomial.monic_X_sub_C lam1)).mul hq2m).mul hp0m
  have hq2d : q2.natDegree = 2 := by
    have : q2 = Polynomial.X ^ 2 + (-Polynomial.C (2 * dA2) * Polynomial.X + Polynomial.C (dA2 ^ 2 - 2 * cA2 ^ 2)) := by
      simp [q2]; ring
    rw [this]; compute_degree!
  have hp0d : p0.natDegree = 2 := by
    have : p0 = Polynomial.X ^ 2 + (-Polynomial.C trH0 * Polynomial.X + Polynomial.C detH0) := by
      simp [p0]; ring
    rw [this]; compute_degree!
  have hP_deg : P.natDegree = 6 := by
    have h1 : (Polynomial.X * (Polynomial.X - Polynomial.C lam1)).natDegree = 2 := by
      rw [Polynomial.natDegree_mul Polynomial.X_ne_zero (Polynomial.monic_X_sub_C lam1).ne_zero,
        Polynomial.natDegree_X, Polynomial.natDegree_X_sub_C]
    have h2 : (Polynomial.X * (Polynomial.X - Polynomial.C lam1) * q2).natDegree = 4 := by
      rw [Polynomial.natDegree_mul
        (Polynomial.monic_X.mul (Polynomial.monic_X_sub_C lam1)).ne_zero hq2m.ne_zero, h1, hq2d]
    rw [Polynomial.natDegree_mul
      ((Polynomial.monic_X.mul (Polynomial.monic_X_sub_C lam1)).mul hq2m).ne_zero hp0m.ne_zero, h2, hp0d]
  have hm_eq_P : m = P := by
    obtain ⟨k, hk⟩ := hdvd_P
    have hk_ne : k ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hk; exact hm_ne hk
    have hk_deg : k.natDegree = 0 := by
      have := Polynomial.natDegree_mul hP_monic.ne_zero hk_ne
      rw [← hk, hdeg, hP_deg] at this
      omega
    have hk_monic : k.Monic := by
      have hlc : m.leadingCoeff = P.leadingCoeff * k.leadingCoeff := by
        rw [hk, Polynomial.leadingCoeff_mul]
      rw [hm_monic.leadingCoeff, hP_monic.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hk1 : k = 1 := Polynomial.eq_one_of_monic_natDegree_zero hk_monic hk_deg
    rw [hk, hk1, mul_one]
  have hP5 : P.coeff 5 = -(3 * bval ^ 3 / 2 + 4 * bval + 8 / bval) := by
    have hP_exp : P = Polynomial.X ^ 6 - Polynomial.C (lam1 + 2 * dA2 + trH0) * Polynomial.X ^ 5 +
        (Polynomial.C (lam1 * (2 * dA2 + trH0) + 2 * dA2 * trH0 + (dA2 ^ 2 - 2 * cA2 ^ 2) + detH0) * Polynomial.X ^ 4 -
         Polynomial.C (lam1 * (2 * dA2 * trH0 + (dA2 ^ 2 - 2 * cA2 ^ 2) + detH0) +
           2 * dA2 * detH0 + trH0 * (dA2 ^ 2 - 2 * cA2 ^ 2)) * Polynomial.X ^ 3 +
         Polynomial.C (lam1 * (2 * dA2 * detH0 + trH0 * (dA2 ^ 2 - 2 * cA2 ^ 2)) +
           (dA2 ^ 2 - 2 * cA2 ^ 2) * detH0) * Polynomial.X ^ 2 -
         Polynomial.C (lam1 * (dA2 ^ 2 - 2 * cA2 ^ 2) * detH0) * Polynomial.X) := by
      simp only [P, q2, p0, map_add, map_mul]
      ring
    rw [hP_exp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, Polynomial.coeff_X]
    norm_num
    simp only [lam1, dA2, trH0]
    field_simp [hb]
    ring
  rw [hm_eq_P, hP5] at hcoeff
  have hc31 : Nat.choose (4 - 1) ((4 - 1) / 2) = 3 := by decide
  rw [hc31] at hcoeff
  have hmulX := congr_arg (fun t => 2 * bval * t) hcoeff
  have hLHS : 2 * bval * -(3 * bval ^ 3 / 2 + 4 * bval + 8 / bval) =
      algebraMap (Polynomial ℂ) PonciniB2.K
        (-(3 * Polynomial.X ^ 4 + 8 * Polynomial.X ^ 2 + 16)) := by
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat, RatFunc.algebraMap_X,
      bval, PonciniB2.beta]
    field_simp [RatFunc.X_ne_zero]
    ring
  have hRHS : 2 * bval *
      (-((-1 : PonciniB2.K) ^ 4) * ((4 / 2 : ℕ) : PonciniB2.K) * ((3 : ℕ) : PonciniB2.K) / 2 ^ (4 - 2) *
        algebraMap (Polynomial ℂ) PonciniB2.K
          (Polynomial.X ^ (4 - 1) +
            Polynomial.C (4 * ((4 - 2 : ℕ) : ℂ) / ((4 - 1 : ℕ) : ℂ)) *
              Polynomial.X ^ (4 - 3) + r)) =
      algebraMap (Polynomial ℂ) PonciniB2.K
        ((-3 : Polynomial ℂ) * Polynomial.X *
          (Polynomial.X ^ (4 - 1) +
            Polynomial.C (4 * ((4 - 2 : ℕ) : ℂ) / ((4 - 1 : ℕ) : ℂ)) *
              Polynomial.X ^ (4 - 3) + r)) := by
    simp only [map_mul, map_neg, map_ofNat, RatFunc.algebraMap_X, bval, PonciniB2.beta]
    norm_num
    ring
  rw [hLHS, hRHS] at hmulX
  have hpoly := RatFunc.algebraMap_injective ℂ hmulX
  have heval0 := congr_arg (Polynomial.eval (0 : ℂ)) hpoly
  norm_num at heval0

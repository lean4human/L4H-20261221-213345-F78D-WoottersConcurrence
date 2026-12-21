import Target
import Mathlib

open scoped BigOperators ComplexOrder MatrixOrder Matrix
open Matrix Polynomial

private theorem weighted_square_norm (r : ℝ) (hr : 0 ≤ r) (z : ℂ) :
    ‖(r : ℂ) * z ^ 2‖ = r * ‖z‖ ^ 2 := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]

theorem rotated_diagonal_concurrence_lower
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J]
    (r : J → ℝ) (hr : ∀ j, 0 ≤ r j) (U : I → J → ℂ)
    (hColumns : ∀ j, (∑ i, ‖U i j‖ ^ 2) = 1) (j : J) :
    max 0 (2 * r j - ∑ k, r k) ≤
      ∑ i, ‖∑ k, (r k : ℂ) * U i k ^ 2‖ := by
  let rest := (Finset.univ : Finset J).erase j
  have hFull : insert j rest = Finset.univ := Finset.insert_erase (Finset.mem_univ j)
  have hNot : j ∉ rest := Finset.notMem_erase j _
  have hRow (i : I) :
      r j * ‖U i j‖ ^ 2 - ∑ k ∈ rest, r k * ‖U i k‖ ^ 2 ≤
        ‖∑ k, (r k : ℂ) * U i k ^ 2‖ := by
    rw [← hFull, Finset.sum_insert hNot]
    let x : ℂ := (r j : ℂ) * U i j ^ 2
    let y : ℂ := ∑ k ∈ rest, (r k : ℂ) * U i k ^ 2
    have hy : ‖y‖ ≤ ∑ k ∈ rest, r k * ‖U i k‖ ^ 2 := by
      apply (norm_sum_le rest _).trans_eq
      apply Finset.sum_congr rfl
      intro k _
      exact weighted_square_norm (r k) (hr k) _
    have hx : ‖x‖ = r j * ‖U i j‖ ^ 2 := weighted_square_norm (r j) (hr j) _
    have hTri := norm_sub_le (x + y) y
    rw [add_sub_cancel_right, hx] at hTri
    change _ ≤ ‖x + y‖
    linarith only [hTri, hy]
  have hSum := Finset.sum_le_sum (s := (Finset.univ : Finset I)) fun i _ => hRow i
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hColumns, mul_one,
    Finset.sum_comm] at hSum
  simp_rw [← Finset.mul_sum, hColumns, mul_one] at hSum
  have hTotal : (∑ k, r k) = r j + ∑ k ∈ rest, r k := by
    conv_lhs => rw [← hFull, Finset.sum_insert hNot]
  rw [hTotal]
  exact max_le (Finset.sum_nonneg fun i _ => norm_nonneg _) (by linarith only [hSum])

private theorem norm_eq_of_sq_eq {z : ℂ} {a : ℝ} (ha : 0 ≤ a) (hz : ‖z‖ ^ 2 = a ^ 2) :
    ‖z‖ = a := by
  have hn := norm_nonneg z
  nlinarith [mul_nonneg hn ha]

theorem two_complex_lengths_with_real_sum (a b t : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hl : |a - b| ≤ t) (hu : t ≤ a + b) :
    ∃ z w : ℂ, ‖z‖ = a ∧ ‖w‖ = b ∧ z + w = (t : ℂ) := by
  have ht : 0 ≤ t := (abs_nonneg _).trans hl
  by_cases hZero : t = 0
  · have hab : a = b := by
      have h := abs_le.mp hl
      linarith
    refine ⟨(a : ℂ), -(b : ℂ), ?_, ?_, ?_⟩
    · simp [Complex.norm_real, Real.norm_of_nonneg ha]
    · simp [Complex.norm_real, Real.norm_of_nonneg hb]
    · simp [hab, hZero]
  · have ht' : 0 < t := lt_of_le_of_ne ht (Ne.symm hZero)
    obtain ⟨hNeg, hPos⟩ := abs_le.mp hl
    let x := (t ^ 2 + a ^ 2 - b ^ 2) / (2 * t)
    have hX : 2 * t * x = t ^ 2 + a ^ 2 - b ^ 2 := by
      dsimp [x]
      field_simp
    have hSmall : (t - a) ^ 2 ≤ b ^ 2 := by
      have h₁ : 0 ≤ b - (t - a) := by linarith
      have h₂ : 0 ≤ b + (t - a) := by linarith
      nlinarith only [mul_nonneg h₁ h₂]
    have hBig : b ^ 2 ≤ (t + a) ^ 2 := by
      have h₁ : 0 ≤ t + a - b := by linarith
      have h₂ : 0 ≤ t + a + b := by positivity
      nlinarith only [mul_nonneg h₁ h₂]
    have hx₁ : -a ≤ x := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * t by positivity)
      rw [hX]
      nlinarith only [hBig]
    have hx₂ : x ≤ a := by
      apply le_of_mul_le_mul_left _ (show 0 < 2 * t by positivity)
      rw [hX]
      nlinarith only [hSmall]
    let y := Real.sqrt (a ^ 2 - x ^ 2)
    have hy : y ^ 2 = a ^ 2 - x ^ 2 := by
      apply Real.sq_sqrt
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx₂) (by linarith only [hx₁] : 0 ≤ a + x)]
    let z : ℂ := ⟨x, y⟩
    let w : ℂ := (t : ℂ) - z
    refine ⟨z, w, norm_eq_of_sq_eq ha ?_, norm_eq_of_sq_eq hb ?_, ?_⟩
    · rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, z]
      nlinarith only [hy]
    · rw [Complex.sq_norm]
      simp only [Complex.normSq_apply, w, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im, z]
      nlinarith only [hy, hX]
    · dsimp [w]
      ring

theorem complex_length_has_unit_square_phase (z : ℂ) (a : ℝ) (ha : 0 ≤ a)
    (hNorm : ‖z‖ = a) : ∃ u : ℂ, ‖u‖ = 1 ∧ (a : ℂ) * u ^ 2 = z := by
  by_cases hZero : a = 0
  · have hz : z = 0 := norm_eq_zero.mp (hNorm.trans hZero)
    exact ⟨1, norm_one, by simp [hZero, hz]⟩
  · obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (z / (a : ℂ)) zero_lt_two
    refine ⟨u, norm_eq_of_sq_eq zero_le_one ?_, ?_⟩
    · rw [← norm_pow, hu, norm_div, Complex.norm_real, Real.norm_of_nonneg ha, hNorm,
        div_self hZero, one_pow]
    · rw [hu]
      have hComplex : (a : ℂ) ≠ 0 := by exact_mod_cast hZero
      field_simp [hComplex]

theorem balanced_four_lengths_have_cancelling_square_phases
    (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hA : a ≤ b + c + d) (hB : b ≤ a + c + d)
    (hC : c ≤ d + a + b) (hD : d ≤ c + a + b) :
    ∃ p q r s : ℂ, ‖p‖ = 1 ∧ ‖q‖ = 1 ∧ ‖r‖ = 1 ∧ ‖s‖ = 1 ∧
      (a : ℂ) * p ^ 2 + (b : ℂ) * q ^ 2 + (c : ℂ) * r ^ 2 + (d : ℂ) * s ^ 2 = 0 := by
  let t := max |a - b| |c - d|
  have hAB : t ≤ a + b := by
    apply max_le
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hCD : t ≤ c + d := by
    apply max_le
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
    · exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨z₁, z₂, hz₁, hz₂, hz⟩ :=
    two_complex_lengths_with_real_sum a b t ha hb (le_max_left _ _) hAB
  obtain ⟨z₃, z₄, hz₃, hz₄, hw⟩ :=
    two_complex_lengths_with_real_sum c d t hc hd (le_max_right _ _) hCD
  obtain ⟨p, hp, h₁⟩ := complex_length_has_unit_square_phase z₁ a ha hz₁
  obtain ⟨q, hq, h₂⟩ := complex_length_has_unit_square_phase z₂ b hb hz₂
  obtain ⟨r, hr, h₃⟩ := complex_length_has_unit_square_phase (-z₃) c hc (by simpa)
  obtain ⟨s, hs, h₄⟩ := complex_length_has_unit_square_phase (-z₄) d hd (by simpa)
  refine ⟨p, q, r, s, hp, hq, hr, hs, ?_⟩
  rw [h₁, h₂, h₃, h₄, hz]
  linear_combination -hw

def hadamardFourSigns : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

private theorem hadamardFour_star (i j : Fin 4) :
    star (hadamardFourSigns i j) = hadamardFourSigns i j := by
  fin_cases i <;> fin_cases j <;> simp [hadamardFourSigns]

private theorem hadamardFour_sq (i j : Fin 4) : hadamardFourSigns i j ^ 2 = 1 := by
  fin_cases i <;> fin_cases j <;> norm_num [hadamardFourSigns]

private theorem hadamardFour_columns (j k : Fin 4) :
    (∑ i, hadamardFourSigns i j * hadamardFourSigns i k) =
      if j = k then 4 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [hadamardFourSigns, Fin.sum_univ_four]

private noncomputable def mixPhase (p : Fin 4 → ℂ) (i k : Fin 4) : ℂ :=
  (hadamardFourSigns i k / 2) * p k

private theorem norm_one_star_mul {z : ℂ} (hz : ‖z‖ = 1) : star z * z = 1 := by
  have h := Complex.sq_norm z
  rw [hz, one_pow] at h
  apply Complex.ext
  · simpa [Complex.mul_re, Complex.normSq_apply] using h.symm
  · simp [Complex.mul_im]
    ring

theorem mixPhase_orthonormal_columns (p : Fin 4 → ℂ) (hp : ∀ j, ‖p j‖ = 1)
    (j k : Fin 4) :
    (∑ i, star (mixPhase p i j) * mixPhase p i k) = (if j = k then 1 else 0) := by
  have hTerms (i : Fin 4) : star (mixPhase p i j) * mixPhase p i k =
      (hadamardFourSigns i j * hadamardFourSigns i k) * (star (p j) * p k / 4) := by
    simp only [mixPhase, star_mul, star_div₀, hadamardFour_star, star_ofNat]
    ring
  simp_rw [hTerms]
  rw [← Finset.sum_mul, hadamardFour_columns]
  by_cases h : j = k
  · subst k
    rw [norm_one_star_mul (hp j)]
    norm_num
  · simp [h]

theorem mixPhase_concurrence_cost (p : Fin 4 → ℂ) (r : Fin 4 → ℝ) :
    (∑ i, ‖∑ k, (r k : ℂ) * mixPhase p i k ^ 2‖) =
      ‖∑ k, (r k : ℂ) * p k ^ 2‖ := by
  let total : ℂ := ∑ k, (r k : ℂ) * p k ^ 2
  have hSquares (i k : Fin 4) : (mixPhase p i k) ^ 2 = p k ^ 2 / 4 := by
    unfold mixPhase
    rw [mul_pow, div_pow, hadamardFour_sq]
    ring
  have hTerm (i : Fin 4) : (∑ k, (r k : ℂ) * mixPhase p i k ^ 2) = total / 4 := by
    unfold total
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro k _
    rw [hSquares]
    ring
  simp_rw [hTerm]
  simp [total]
  ring

theorem four_radii_optimal_phases (r : Fin 4 → ℝ) (hr : ∀ k, 0 ≤ r k)
    (j : Fin 4) (hj : ∀ k, r k ≤ r j) :
    ∃ p : Fin 4 → ℂ, (∀ k, ‖p k‖ = 1) ∧
      ‖∑ k, (r k : ℂ) * p k ^ 2‖ = max 0 (2 * r j - ∑ k, r k) := by
  by_cases hBalance : 2 * r j ≤ ∑ k, r k
  · have hAll (k : Fin 4) : 2 * r k ≤ ∑ k, r k := by linarith only [hj k, hBalance]
    have hFour : (∑ k, r k) = r 0 + r 1 + r 2 + r 3 := by
      simp only [Fin.sum_univ_four]
    obtain ⟨p₀, p₁, p₂, p₃, hp₀, hp₁, hp₂, hp₃, hEq⟩ :=
      balanced_four_lengths_have_cancelling_square_phases
        (r 0) (r 1) (r 2) (r 3) (hr 0) (hr 1) (hr 2) (hr 3)
        (by linarith only [hAll 0, hFour]) (by linarith only [hAll 1, hFour])
        (by linarith only [hAll 2, hFour]) (by linarith only [hAll 3, hFour])
    refine ⟨![p₀, p₁, p₂, p₃], ?_, ?_⟩
    · intro k
      fin_cases k <;> assumption
    · rw [max_eq_left (sub_nonpos.mpr hBalance)]
      have hSum : (∑ k, (r k : ℂ) * (![p₀, p₁, p₂, p₃] : Fin 4 → ℂ) k ^ 2) = 0 := by
        simpa [Fin.sum_univ_four] using hEq
      rw [hSum, norm_zero]
  · let p : Fin 4 → ℂ := fun k => if k = j then 1 else Complex.I
    refine ⟨p, fun k => by by_cases h : k = j <;> simp [p, h], ?_⟩
    have hSum : (∑ k, (r k : ℂ) * p k ^ 2) =
        ((2 * r j - ∑ k, r k : ℝ) : ℂ) := by
      let rest := (Finset.univ : Finset (Fin 4)).erase j
      have hFull : insert j rest = Finset.univ := Finset.insert_erase (Finset.mem_univ j)
      have hNot : j ∉ rest := Finset.notMem_erase j _
      rw [← hFull, Finset.sum_insert hNot, Finset.sum_insert hNot]
      have hRest : (∑ k ∈ rest, (r k : ℂ) * p k ^ 2) =
          ∑ k ∈ rest, -(r k : ℂ) := by
        apply Finset.sum_congr rfl
        intro k hk
        have h : k ≠ j := (Finset.mem_erase.mp hk).1
        simp [p, h, Complex.I_sq]
      rw [hRest, Finset.sum_neg_distrib]
      simp [p, Complex.ofReal_sum]
      ring
    have hPos : 0 ≤ 2 * r j - ∑ k, r k := sub_nonneg.mpr (le_of_not_ge hBalance)
    rw [hSum, Complex.norm_real, Real.norm_of_nonneg hPos, max_eq_right hPos]

theorem four_radii_mixing_attains_formula (r : Fin 4 → ℝ) (hr : ∀ k, 0 ≤ r k)
    (j : Fin 4) (hj : ∀ k, r k ≤ r j) :
    ∃ U : Fin 4 → Fin 4 → ℂ,
      (∀ j k, (∑ i, star (U i j) * U i k) = if j = k then 1 else 0) ∧
      (∑ i, ‖∑ k, (r k : ℂ) * U i k ^ 2‖) = max 0 (2 * r j - ∑ k, r k) := by
  obtain ⟨p, hp, hCost⟩ := four_radii_optimal_phases r hr j hj
  exact ⟨mixPhase p, mixPhase_orthonormal_columns p hp,
    (mixPhase_concurrence_cost p r).trans hCost⟩

theorem spinFlip_bilinear_det (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (∑ i : Fin 2 × Fin 2, ∑ j : Fin 2 × Fin 2,
      C i.1 i.2 * spinFlipOperator i j * C j.1 j.2) = -2 * C.det := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, spinFlipOperator, pauliYMatrix,
    Matrix.det_fin_two]
  norm_num [Complex.I_sq]
  ring

def takagiRealBlock {I : Type*} (A : Matrix I I ℂ) : Matrix (I ⊕ I) (I ⊕ I) ℝ :=
  Matrix.fromBlocks (A.map Complex.re) (A.map Complex.im) (A.map Complex.im) (-(A.map Complex.re))

theorem takagiRealBlock_isSymm {I : Type*} (A : Matrix I I ℂ) (hA : Aᵀ = A) :
    (takagiRealBlock A).IsSymm := by
  have hRe : (A.map Complex.re)ᵀ = A.map Complex.re :=
    congrArg (fun X : Matrix I I ℂ => X.map Complex.re) hA
  have hIm : (A.map Complex.im)ᵀ = A.map Complex.im :=
    congrArg (fun X : Matrix I I ℂ => X.map Complex.im) hA
  change (takagiRealBlock A)ᵀ = takagiRealBlock A
  simp [takagiRealBlock, Matrix.fromBlocks_transpose, hRe, hIm]

def complexVectorOfRealBlock {I : Type*} (x : I ⊕ I → ℝ) : I → ℂ :=
  fun i => ⟨x (.inl i), x (.inr i)⟩

theorem takagiRealBlock_action {I : Type*} [Fintype I] (A : Matrix I I ℂ) (x : I ⊕ I → ℝ) :
    complexVectorOfRealBlock (takagiRealBlock A *ᵥ x) =
      A *ᵥ (fun i => star (complexVectorOfRealBlock x i)) := by
  ext i : 1
  apply Complex.ext
  · simp [takagiRealBlock, complexVectorOfRealBlock, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Complex.mul_re, Finset.sum_add_distrib]
  · simp [takagiRealBlock, complexVectorOfRealBlock, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Complex.mul_im, Finset.sum_add_distrib]
    abel

theorem symmetric_matrix_has_unit_coneigenvector
    {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    (A : Matrix I I ℂ) (hA : Aᵀ = A) :
    ∃ (value : ℝ) (v : I → ℂ),
      (∑ i, Complex.normSq (v i)) = 1 ∧
      A *ᵥ (fun i => star (v i)) = fun i => (value : ℂ) * v i := by
  let B := takagiRealBlock A
  have hB : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (takagiRealBlock_isSymm A hA)
  let j : I ⊕ I := Sum.inl (Classical.choice inferInstance)
  let value := hB.eigenvalues j
  let x := hB.eigenvectorBasis j
  let v := complexVectorOfRealBlock (⇑x)
  have hx : ‖x‖ = 1 := hB.eigenvectorBasis.orthonormal.1 j
  have hSquares := EuclideanSpace.real_norm_sq_eq x
  rw [hx, one_pow, Fintype.sum_sum_type] at hSquares
  have hNorm : (∑ i, Complex.normSq (v i)) = 1 := by
    simp only [v, complexVectorOfRealBlock, Complex.normSq_apply, ← pow_two, Finset.sum_add_distrib]
    exact hSquares.symm
  refine ⟨value, v, hNorm, ?_⟩
  rw [← takagiRealBlock_action]
  have hEigen := hB.mulVec_eigenvectorBasis j
  change takagiRealBlock A *ᵥ ⇑x = (value • ⇑x) at hEigen
  rw [hEigen]
  funext i
  apply Complex.ext
  · simp [complexVectorOfRealBlock, v, Complex.mul_re]
  · simp [complexVectorOfRealBlock, v, Complex.mul_im]

abbrev QubitPair := Fin 2 × Fin 2

abbrev TwoQubitMatrix := Matrix QubitPair QubitPair ℂ

theorem spinFlipOperator_hermitian : spinFlipOperator.IsHermitian := by
  apply Matrix.ext
  rintro ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [spinFlipOperator, pauliYMatrix, Matrix.conjTranspose_apply, Complex.I_sq]

theorem spinFlipOperator_transpose : spinFlipOperatorᵀ = spinFlipOperator := by
  ext i j
  rcases i with ⟨a, b⟩
  rcases j with ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [spinFlipOperator, pauliYMatrix, Matrix.transpose_apply, Complex.I_sq]

theorem spinFlip_eq_of_hermitian (ρ : TwoQubitMatrix) (hρ : ρ.IsHermitian) :
    spinFlip ρ = spinFlipOperator * ρᵀ * spinFlipOperator := by
  have hEntry : ρ.map star = ρᵀ := by
    ext i j
    exact congrArg (fun X : TwoQubitMatrix => X j i) hρ.eq
  unfold spinFlip
  rw [hEntry]

theorem spinFlip_posSemidef (ρ : TwoQubitMatrix) (hρ : ρ.PosSemidef) :
    (spinFlip ρ).PosSemidef := by
  rw [spinFlip_eq_of_hermitian _ hρ.isHermitian]
  simpa only [spinFlipOperator_hermitian.eq] using
    (Matrix.posSemidef_transpose_iff.mpr hρ).mul_mul_conjTranspose_same spinFlipOperator

noncomputable def woottersSymmetricMatrix (ρ : TwoQubitMatrix) : TwoQubitMatrix :=
  (CFC.sqrt ρ)ᵀ * spinFlipOperator * CFC.sqrt ρ

theorem woottersSymmetricMatrix_transpose (ρ : TwoQubitMatrix) :
    (woottersSymmetricMatrix ρ)ᵀ = woottersSymmetricMatrix ρ := by
  simp [woottersSymmetricMatrix, Matrix.transpose_mul, spinFlipOperator_transpose, Matrix.mul_assoc]

theorem wootters_gram_eq (ρ : TwoQubitMatrix) (hρ : ρ.PosSemidef) :
    (woottersSymmetricMatrix ρ).conjTranspose * woottersSymmetricMatrix ρ =
      (CFC.sqrt ρ * CFC.sqrt (spinFlip ρ)) *
        (CFC.sqrt ρ * CFC.sqrt (spinFlip ρ)).conjTranspose := by
  let S := CFC.sqrt ρ
  let T := CFC.sqrt (spinFlip ρ)
  have hS : S.IsHermitian := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have hT : T.IsHermitian := (CFC.sqrt_nonneg (spinFlip ρ)).posSemidef.isHermitian
  have hST : Sᵀ.IsHermitian :=
    (Matrix.posSemidef_transpose_iff.mpr (CFC.sqrt_nonneg ρ).posSemidef).isHermitian
  have hS2 : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hT2 : T * T = spinFlip ρ :=
    CFC.sqrt_mul_sqrt_self _ (spinFlip_posSemidef _ hρ).nonneg
  have hS2T : Sᵀ * Sᵀ = ρᵀ := by
    simpa only [Matrix.transpose_mul] using congrArg Matrix.transpose hS2
  change (Sᵀ * spinFlipOperator * S).conjTranspose * (Sᵀ * spinFlipOperator * S) =
    (S * T) * (S * T).conjTranspose
  simp only [Matrix.conjTranspose_mul, hS.eq, hT.eq, hST.eq, spinFlipOperator_hermitian.eq]
  calc
    _ = S * (spinFlipOperator * (Sᵀ * Sᵀ) * spinFlipOperator) * S := by noncomm_ring
    _ = S * spinFlip ρ * S := by rw [hS2T, spinFlip_eq_of_hermitian _ hρ.isHermitian]
    _ = S * (T * T) * S := by rw [hT2]
    _ = _ := by noncomm_ring

theorem diagonal_gram_factorization
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (σ : I → ℝ) (Y : Matrix I J ℂ)
    (hGram : Y * Y.conjTranspose = Matrix.diagonal (fun i => ((σ i ^ 2 : ℝ) : ℂ))) :
    ∃ W : Matrix I J ℂ,
      Matrix.diagonal (fun i => (σ i : ℂ)) * W = Y ∧
      W * W.conjTranspose = Matrix.diagonal (fun i => if σ i = 0 then 0 else 1) := by
  classical
  let inverse : Matrix I I ℂ := Matrix.diagonal (fun i => ((σ i : ℂ)⁻¹))
  let W := inverse * Y
  have hInvHermitian : inverse.conjTranspose = inverse := by
    ext i k
    by_cases h : i = k
    · subst k
      simp [inverse]
    · simp [inverse, h, Ne.symm h]
  refine ⟨W, ?_, ?_⟩
  · ext i j
    change (Matrix.diagonal (fun i => (σ i : ℂ)) * (inverse * Y)) i j = Y i j
    simp only [Matrix.diagonal_mul, inverse]
    by_cases hi : σ i = 0
    · have hEntry := congrArg (fun M : Matrix I I ℂ => M i i) hGram
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply_eq, hi, zero_pow (by decide : 2 ≠ 0), Complex.ofReal_zero] at hEntry
      have hSq (k : J) : (Y i k * star (Y i k)).re = Complex.normSq (Y i k) := by
        simp [Complex.mul_re, Complex.normSq_apply]
      have hSum : (∑ k, Complex.normSq (Y i k)) = 0 := by
        simpa only [Complex.re_sum, Complex.zero_re, hSq] using congrArg Complex.re hEntry
      have hZero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun k _ => Complex.normSq_nonneg (Y i k))).mp hSum j (Finset.mem_univ j)
      simp [hi, Complex.normSq_eq_zero.mp hZero]
    · have hσ : (σ i : ℂ) ≠ 0 := by exact_mod_cast hi
      rw [← mul_assoc, mul_inv_cancel₀ hσ, one_mul]
  · calc
      W * W.conjTranspose = inverse * (Y * Y.conjTranspose) * inverse := by
        unfold W
        rw [Matrix.conjTranspose_mul, hInvHermitian]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [hGram]
        unfold inverse
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases hi : σ i = 0
        · simp [hi]
        · have hσ : (σ i : ℂ) ≠ 0 := by exact_mod_cast hi
          push_cast
          simp only [ite_eq_right hi]
          field_simp [hσ]

theorem hermitian_gram_factorization_with_padding
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I]
    (S : Matrix I I ℂ) (hS : S.IsHermitian) (Y : Matrix I J ℂ)
    (hGram : Y * Y.conjTranspose = S * S) :
    ∃ W : Matrix I (J ⊕ I) ℂ,
      S * W = Matrix.fromCols Y 0 ∧ W * W.conjTranspose = 1 := by
  classical
  let σ : I → ℝ := hS.eigenvalues
  let U : Matrix I I ℂ := hS.eigenvectorUnitary
  let D : Matrix I I ℂ := Matrix.diagonal fun i => (σ i : ℂ)
  let Y' := U.conjTranspose * Y
  have hU : U.conjTranspose * U = 1 := Unitary.coe_star_mul_self hS.eigenvectorUnitary
  have hUU : U * U.conjTranspose = 1 := Unitary.coe_mul_star_self hS.eigenvectorUnitary
  have hSpec : S = U * D * U.conjTranspose := hS.spectral_theorem
  have hSU : S * U = U * D := by
    rw [hSpec, Matrix.mul_assoc (U * D), hU, Matrix.mul_one]
  have hUS : U.conjTranspose * S = D * U.conjTranspose := by
    rw [hSpec]
    simp only [← Matrix.mul_assoc, hU, Matrix.one_mul]
  have hY' : Y' * Y'.conjTranspose = Matrix.diagonal (fun i => ((σ i ^ 2 : ℝ) : ℂ)) := by
    calc
      _ = U.conjTranspose * (Y * Y.conjTranspose) * U := by
        unfold Y'
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = D * D := by
        rw [hGram, ← Matrix.mul_assoc, hUS, Matrix.mul_assoc D U.conjTranspose S,
          hUS]
        simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
      _ = _ := by simp [D, Matrix.diagonal_mul_diagonal, pow_two]
  obtain ⟨W', hDW', hRows⟩ := diagonal_gram_factorization σ Y' hY'
  let Z : Matrix I I ℂ := Matrix.diagonal fun i => if σ i = 0 then 1 else 0
  have hDZ : D * Z = 0 := by
    simp only [D, Z, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hi : i = j
    · subst j
      by_cases hz : σ i = 0 <;> simp [hz]
    · simp [hi]
  have hZ : Z.conjTranspose = Z := by
    ext i j
    by_cases hi : i = j
    · subst j
      by_cases hz : σ i = 0 <;> simp [Z, hz]
    · simp [Z, hi, Ne.symm hi]
  have hSum : W' * W'.conjTranspose + Z * Z.conjTranspose = 1 := by
    rw [hRows, hZ]
    simp only [Z, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hi : i = j
    · subst j
      by_cases hz : σ i = 0 <;> simp [hz]
    · simp [hi]
  have hY : U * Y' = Y := by
    unfold Y'
    rw [← Matrix.mul_assoc, hUU, Matrix.one_mul]
  let padded := Matrix.fromCols W' Z
  have hPad : padded * padded.conjTranspose = 1 := by
    unfold padded
    rw [Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows, hSum]
  refine ⟨U * padded, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, hSU, Matrix.mul_assoc]
    unfold padded
    rw [Matrix.mul_fromCols, hDW', hDZ, Matrix.mul_fromCols, hY, Matrix.mul_zero]
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = U * (padded * padded.conjTranspose) * U.conjTranspose := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hPad, Matrix.mul_one, hUU]

noncomputable def weightedEnsembleMatrix {I : Type*} (w : I → ℝ)
    (C : I → Matrix (Fin 2) (Fin 2) ℂ) : Matrix QubitPair I ℂ :=
  fun p i => (Real.sqrt (w i) : ℂ) * C i p.1 p.2

theorem weightedEnsembleMatrix_gram {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (C : I → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : TwoQubitMatrix)
    (hDensity : ∀ a b, (∑ i, (w i : ℂ) * branchDensity (C i) a b) = ρ a b) :
    weightedEnsembleMatrix w C * (weightedEnsembleMatrix w C).conjTranspose = ρ := by
  ext a b
  simp only [Matrix.mul_apply, weightedEnsembleMatrix, Matrix.conjTranspose_apply, star_mul,
    Complex.star_def, Complex.conj_ofReal]
  rw [← hDensity a b]
  apply Finset.sum_congr rfl
  intro i _
  have hs : (Real.sqrt (w i) : ℂ) ^ 2 = (w i : ℂ) := by exact_mod_cast Real.sq_sqrt (hw i)
  unfold branchDensity
  rw [Complex.star_def]
  calc
    _ = (Real.sqrt (w i) : ℂ) ^ 2 * (C i a.1 a.2 * (starRingEnd ℂ) (C i b.1 b.2)) := by ring
    _ = _ := by rw [hs]

theorem weightedEnsembleMatrix_diagonal_concurrence {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (C : I → Matrix (Fin 2) (Fin 2) ℂ) (i : I) :
    ‖(((weightedEnsembleMatrix w C)ᵀ * spinFlipOperator) * weightedEnsembleMatrix w C) i i‖ =
      w i * (2 * ‖(C i).det‖) := by
  let s : ℂ := Real.sqrt (w i)
  have hs : s ^ 2 = (w i : ℂ) := by dsimp [s]; exact_mod_cast Real.sq_sqrt (hw i)
  have hEntry (a b : QubitPair) :
      ((weightedEnsembleMatrix w C)ᵀ) i a * spinFlipOperator a b *
        weightedEnsembleMatrix w C b i =
      s ^ 2 * (C i a.1 a.2 * spinFlipOperator a b * C i b.1 b.2) := by
    simp only [Matrix.transpose_apply, weightedEnsembleMatrix, s]
    ring
  have hMatrix : (((weightedEnsembleMatrix w C)ᵀ * spinFlipOperator) *
      weightedEnsembleMatrix w C) i i = s ^ 2 * (-2 * (C i).det) := by
    simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [hEntry, ← Finset.mul_sum]
    rw [spinFlip_bilinear_det]
  rw [hMatrix, hs, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw i)]
  norm_num

private noncomputable def columnWeight {I : Type*} (Y : Matrix QubitPair I ℂ) (i : I) : ℝ :=
  ∑ a, Complex.normSq (Y a i)

private theorem columnWeight_nonneg {I : Type*} (Y : Matrix QubitPair I ℂ) (i : I) :
    0 ≤ columnWeight Y i :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private def fallbackBranch : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b => if a = 0 ∧ b = 0 then 1 else 0

private theorem fallbackBranch_normalized : normalizedBranch fallbackBranch := by
  unfold normalizedBranch
  simp only [Fin.sum_univ_two]
  norm_num [fallbackBranch]

private noncomputable def branchOfColumn {I : Type*}
    (Y : Matrix QubitPair I ℂ) (i : I) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun a b =>
    if columnWeight Y i = 0 then fallbackBranch a b
    else Y (a, b) i / (Real.sqrt (columnWeight Y i) : ℂ)

private theorem branchOfColumn_normalized {I : Type*} (Y : Matrix QubitPair I ℂ) (i : I) :
    normalizedBranch (branchOfColumn Y i) := by
  by_cases hi : columnWeight Y i = 0
  · unfold normalizedBranch at *
    simpa only [normalizedBranch, branchOfColumn, ite_eq_left hi] using fallbackBranch_normalized
  · unfold normalizedBranch
    simp only [branchOfColumn, ite_eq_right hi]
    have hSq : (Real.sqrt (columnWeight Y i)) ^ 2 = columnWeight Y i :=
      Real.sq_sqrt (columnWeight_nonneg Y i)
    simp only [Complex.normSq_div, Complex.normSq_ofReal, ← pow_two, hSq, ← Finset.sum_div]
    have hSum : (∑ a, ∑ b, Complex.normSq (Y (a, b) i)) = columnWeight Y i := by
      exact (Fintype.sum_prod_type (fun a : QubitPair => Complex.normSq (Y a i))).symm
    rw [hSum, div_self hi]

private theorem weighted_reconstructs_columns {I : Type*} (Y : Matrix QubitPair I ℂ) :
    weightedEnsembleMatrix (columnWeight Y) (branchOfColumn Y) = Y := by
  ext p i
  change (Real.sqrt (columnWeight Y i) : ℂ) * branchOfColumn Y i p.1 p.2 = Y p i
  by_cases hi : columnWeight Y i = 0
  · have hZero := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a _ => Complex.normSq_nonneg (Y a i))).mp hi p (Finset.mem_univ p)
    have hEntry := Complex.normSq_eq_zero.mp hZero
    simp [hi, hEntry]
  · simp only [branchOfColumn, ite_eq_right hi]
    have hPos : 0 < columnWeight Y i := lt_of_le_of_ne (columnWeight_nonneg Y i) (Ne.symm hi)
    have hne : (Real.sqrt (columnWeight Y i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 hPos).ne'
    field_simp [hne]

private theorem columnWeight_sum_eq_trace_re {I : Type*} [Fintype I]
    (Y : Matrix QubitPair I ℂ) :
    (∑ i, columnWeight Y i) = (Y * Y.conjTranspose).trace.re := by
  have hNorm (z : ℂ) : (z * star z).re = Complex.normSq z := by
    simp [Complex.mul_re, Complex.normSq_apply]
  unfold Matrix.trace columnWeight
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum, hNorm]
  exact Finset.sum_comm

theorem gram_diagonal_concurrence_is_ensemble_cost {n : ℕ}
    (ρ : TwoQubitMatrix) (hTrace : ρ.trace = 1)
    (Y : Matrix QubitPair (Fin n) ℂ) (hGram : Y * Y.conjTranspose = ρ) :
    (∑ i, ‖((Yᵀ * spinFlipOperator) * Y) i i‖) ∈ concurrenceCosts ρ := by
  let w := columnWeight Y
  let C := branchOfColumn Y
  have hw : ∀ i, 0 ≤ w i := columnWeight_nonneg Y
  have hY : weightedEnsembleMatrix w C = Y := weighted_reconstructs_columns Y
  have hSum : (∑ i, w i) = 1 := by
    have h := columnWeight_sum_eq_trace_re Y
    rwa [hGram, hTrace, Complex.one_re] at h
  refine ⟨n, w, C, hw, hSum, branchOfColumn_normalized Y, ?_, ?_⟩
  · intro a b
    have hEntry := congrArg (fun M : TwoQubitMatrix => M a b) hGram
    rw [← hY] at hEntry
    simp only [Matrix.mul_apply, weightedEnsembleMatrix, Matrix.conjTranspose_apply, star_mul,
      Complex.star_def, Complex.conj_ofReal] at hEntry
    rw [← hEntry]
    apply Finset.sum_congr rfl
    intro i _
    have hs : (Real.sqrt (w i) : ℂ) ^ 2 = (w i : ℂ) := by exact_mod_cast Real.sq_sqrt (hw i)
    unfold branchDensity
    rw [Complex.star_def, ← hs]
    ring
  · rw [← hY]
    apply Finset.sum_congr rfl
    intro i _
    exact weightedEnsembleMatrix_diagonal_concurrence w hw C i

private theorem right_gram_of_mul {I J K : Type*} [Fintype I] [Fintype J] [Fintype K]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    (A * B) * (A * B).conjTranspose = A * (B * B.conjTranspose) * A.conjTranspose := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem diagonal_bilinear_entry {I J : Type*} [Fintype I] [DecidableEq I]
    (r : I → ℝ) (K : Matrix I J ℂ) (j : J) :
    ((Kᵀ * Matrix.diagonal (fun i => (r i : ℂ))) * K) j j =
      ∑ i, (r i : ℂ) * (K i j) ^ 2 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem basis_change_bilinear {J : Type*} [Fintype J]
    (ρ : TwoQubitMatrix) (V : Matrix QubitPair (Fin 4) ℂ) (r : Fin 4 → ℝ)
    (hDiagonal : Vᵀ * woottersSymmetricMatrix ρ * V = Matrix.diagonal (fun i => (r i : ℂ)))
    (K : Matrix (Fin 4) J ℂ) :
    let Y := CFC.sqrt ρ * (V * K)
    Yᵀ * spinFlipOperator * Y = Kᵀ * Matrix.diagonal (fun i => (r i : ℂ)) * K := by
  dsimp only
  simp only [Matrix.transpose_mul]
  rw [← hDiagonal]
  unfold woottersSymmetricMatrix
  simp only [Matrix.mul_assoc]

private theorem normalize_rows_of_right_gram {I J : Type*} [Fintype J] [DecidableEq I]
    (K : Matrix I J ℂ) (hK : K * K.conjTranspose = 1) (i : I) :
    (∑ j, ‖K i j‖ ^ 2) = 1 := by
  have h := congrArg (fun A : Matrix I I ℂ => (A i i).re) hK
  have hNorm (j : J) : ((K i j) * star (K i j)).re = ‖K i j‖ ^ 2 := by
    rw [Complex.sq_norm]
    simp [Complex.mul_re, Complex.normSq_apply]
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.re_sum,
    Complex.one_re, hNorm] using h

private theorem compare_maximumRadius (f : QubitPair → ℝ)
    (e : Fin 4 ≃ QubitPair) (j : Fin 4) (hj : ∀ k, f (e k) ≤ f (e j)) :
    maximumRadius f = f (e j) := by
  apply le_antisymm
  · unfold maximumRadius
    exact max_le (max_le (by simpa using hj (e.symm (0,0))) (by simpa using hj (e.symm (0,1))))
      (max_le (by simpa using hj (e.symm (1,0))) (by simpa using hj (e.symm (1,1))))
  · have hAny (p : QubitPair) : f p ≤ maximumRadius f := by
      rcases p with ⟨a, b⟩
      fin_cases a <;> fin_cases b
      · exact (le_max_left _ _).trans (le_max_left _ _)
      · exact (le_max_right _ _).trans (le_max_left _ _)
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _)
    exact hAny (e j)

private theorem bilinear_padded_sum {J : Type*} [Fintype J]
    (Y : Matrix QubitPair J ℂ) :
    let padded := Matrix.fromCols Y (0 : TwoQubitMatrix)
    (∑ i : J ⊕ QubitPair, ‖(paddedᵀ * spinFlipOperator * padded) i i‖) =
      ∑ i : J, ‖(Yᵀ * spinFlipOperator * Y) i i‖ := by
  dsimp only
  rw [Fintype.sum_sum_type]
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.fromCols_apply_inl,
    Matrix.fromCols_apply_inr]

theorem wootters_formula_of_unitary_congruence (ρ : TwoQubitMatrix)
    (hρ : ρ.PosSemidef) (hTrace : ρ.trace = 1) (e : Fin 4 ≃ QubitPair)
    (V : Matrix QubitPair (Fin 4) ℂ)
    (hVL : V.conjTranspose * V = 1) (hVR : V * V.conjTranspose = 1)
    (hDiag : Vᵀ * woottersSymmetricMatrix ρ * V =
      Matrix.diagonal (fun i => (spinFlipRadii ρ (e i) : ℂ))) :
    twoQubitConcurrence ρ = max 0 (2 * maximumRadius (spinFlipRadii ρ) - ∑ i, spinFlipRadii ρ i) := by
  let r : Fin 4 → ℝ := fun i => spinFlipRadii ρ (e i)
  let S := CFC.sqrt ρ
  have hSHerm : S.IsHermitian := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have hSsq : S * S = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have hr : ∀ k, 0 ≤ r k := fun k => Real.sqrt_nonneg _
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ r (Finset.univ_nonempty)
  have hMax : ∀ k, r k ≤ r j := fun k => hj k (Finset.mem_univ k)
  have hRad := compare_maximumRadius (spinFlipRadii ρ) e j hMax
  rw [hRad, ← e.sum_comp (spinFlipRadii ρ)]
  change sInf (concurrenceCosts ρ) = max 0 (2 * r j - ∑ k, r k)
  have hLeast : IsLeast (concurrenceCosts ρ) (max 0 (2 * r j - ∑ k, r k)) := by
    constructor
    · obtain ⟨U, hU, hCost⟩ := four_radii_mixing_attains_formula r hr j hMax
      let K : Matrix (Fin 4) (Fin 4) ℂ := fun k i => U i k
      have hK : K * K.conjTranspose = 1 := by
        ext k l
        change (∑ i, U i k * star (U i l)) = (1 : Matrix (Fin 4) (Fin 4) ℂ) k l
        rw [Matrix.one_apply]
        calc
          _ = ∑ i, star (U i l) * U i k := Finset.sum_congr rfl fun i _ => mul_comm _ _
          _ = _ := by
            rw [hU l k]
            by_cases h : k = l
            · simp [h]
            · simp [h, Ne.symm h]
      let Y := S * (V * K)
      have hGram : Y * Y.conjTranspose = ρ := by
        dsimp only [Y]
        rw [right_gram_of_mul, right_gram_of_mul, hK, Matrix.mul_one, hVR,
          Matrix.mul_one, hSHerm.eq, hSsq]
      have hGoal := gram_diagonal_concurrence_is_ensemble_cost ρ hTrace Y hGram
      rw [basis_change_bilinear ρ V r hDiag K] at hGoal
      simp_rw [diagonal_bilinear_entry] at hGoal
      rwa [hCost] at hGoal
    · rintro x ⟨n, w, C, hw, _, _, hDensity, rfl⟩
      let Y := weightedEnsembleMatrix w C
      have hYY : Y * Y.conjTranspose = S * S := by
        rw [hSsq]
        exact weightedEnsembleMatrix_gram w hw C ρ hDensity
      obtain ⟨W, hSW, hW⟩ := hermitian_gram_factorization_with_padding S hSHerm Y hYY
      let K := V.conjTranspose * W
      have hVK : V * K = W := by
        unfold K
        rw [← Matrix.mul_assoc, hVR, Matrix.one_mul]
      have hK : K * K.conjTranspose = 1 := by
        unfold K
        rw [right_gram_of_mul, hW, Matrix.mul_one, Matrix.conjTranspose_conjTranspose, hVL]
      have hCosts := rotated_diagonal_concurrence_lower r hr
        (fun i k => K k i) (normalize_rows_of_right_gram K hK) j
      have hBilinear := basis_change_bilinear ρ V r hDiag K
      dsimp only at hBilinear
      change (S * (V * K))ᵀ * spinFlipOperator * (S * (V * K)) =
        Kᵀ * Matrix.diagonal (fun i => (r i : ℂ)) * K at hBilinear
      rw [hVK, hSW] at hBilinear
      simp_rw [← diagonal_bilinear_entry r K, ← hBilinear, bilinear_padded_sum] at hCosts
      exact hCosts.trans_eq (Finset.sum_congr rfl fun i _ =>
        weightedEnsembleMatrix_diagonal_concurrence w hw C i)
  exact hLeast.csInf_eq

theorem unitary_with_first_chosen_column {I : Type*} [Fintype I] [DecidableEq I]
    (v : I → ℂ) (hv : (∑ i, Complex.normSq (v i)) = 1) (j₀ : I) :
    ∃ U : Matrix.unitaryGroup I ℂ, ∀ i, U.val i j₀ = v i := by
  classical
  let w : EuclideanSpace ℂ I := WithLp.toLp 2 v
  have hNormSq : ‖w‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Complex.sq_norm, w, hv]
  have hNorm : ‖w‖ = 1 := by nlinarith [norm_nonneg w]
  let chosen : Set I := {j₀}
  have hOrtho : Orthonormal ℂ (chosen.domRestrict (fun _ : I => w)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp [chosen, hNorm, inner_self_eq_norm_sq_to_K]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ I) = Fintype.card I) hOrtho
  let U := (EuclideanSpace.basisFun I ℂ).toBasis.toMatrix b.toBasis
  refine ⟨⟨U, (EuclideanSpace.basisFun I ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  intro i
  have hi : b j₀ = w := hb j₀ (by simp [chosen])
  change U i j₀ = v i
  change (EuclideanSpace.basisFun I ℂ).repr (b j₀) i = v i
  rw [hi]
  rfl

theorem symmetric_matrix_splits_one_coordinate
    {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : Aᵀ = A) (j₀ : I) :
    ∃ (value : ℝ) (U : Matrix.unitaryGroup I ℂ),
      let C := U.valᵀ * A * U.val
      Cᵀ = C ∧ ∀ i, C i j₀ = if i = j₀ then (value : ℂ) else 0 := by
  let _ : Nonempty I := ⟨j₀⟩
  obtain ⟨value, v, hvNorm, hvEig⟩ := symmetric_matrix_has_unit_coneigenvector A hA
  have hvStar : (∑ i, Complex.normSq (star (v i))) = 1 := by
    simpa only [Complex.normSq_apply, Complex.star_def, Complex.conj_re, Complex.conj_im, neg_mul_neg] using hvNorm
  obtain ⟨U, hU⟩ := unitary_with_first_chosen_column (fun i => star (v i)) hvStar j₀
  refine ⟨value, U, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]
  · intro i
    have hEig (a : I) : (A * U.val) a j₀ = (value : ℂ) * v a := by
      simp only [Matrix.mul_apply, hU]
      exact congrFun hvEig a
    have hNorm : (∑ a, U.val a i * v a) = if i = j₀ then 1 else 0 := by
      have h := congrArg (fun M : Matrix I I ℂ => M j₀ i) (Unitary.coe_star_mul_self U)
      change (U.val.conjTranspose * U.val) j₀ i = _ at h
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hU, star_star,
        Matrix.one_apply] at h
      simpa only [mul_comm, eq_comm] using h
    change (U.valᵀ * A * U.val) i j₀ = _
    rw [Matrix.mul_assoc, Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, hEig, mul_left_comm _ (value : ℂ), ← Finset.mul_sum, hNorm]
    by_cases hi : i = j₀ <;> simp [hi]

private def firstAndTail (n : ℕ) : (Fin 1 ⊕ Fin n) ≃ Fin (n + 1) :=
  finSumFinEquiv.trans (finCongr (Nat.add_comm 1 n))

private theorem firstAndTail_left (n : ℕ) (i : Fin 1) :
    firstAndTail n (.inl i) = 0 := by
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  rfl

private theorem firstAndTail_right (n : ℕ) (i : Fin n) :
    firstAndTail n (.inr i) = i.succ := by
  apply Fin.ext
  simp [firstAndTail, finSumFinEquiv_apply_right]

theorem complex_symmetric_real_diagonal_congruence_fin :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), Aᵀ = A →
      ∃ (U : Matrix (Fin n) (Fin n) ℂ) (values : Fin n → ℝ),
        U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 ∧
        Uᵀ * A * U = Matrix.diagonal (fun i => (values i : ℂ)) := by
  intro n
  induction n with
  | zero =>
    intro A _
    refine ⟨1, 0, ?_, ?_, ?_⟩ <;> ext i j <;> exact Fin.elim0 i
  | succ n ih =>
    intro A hA
    obtain ⟨value, U, hSymm, hCol⟩ := symmetric_matrix_splits_one_coordinate A hA 0
    let C := U.valᵀ * A * U.val
    let D := C.submatrix Fin.succ Fin.succ
    have hColumn (i : Fin (n + 1)) : C i 0 = if i = 0 then (value : ℂ) else 0 := hCol i
    have hRow (i : Fin (n + 1)) : C 0 i = if i = 0 then (value : ℂ) else 0 := by
      have h := congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ => M i 0) hSymm
      exact h.trans (hCol i)
    have hD : Dᵀ = D := by
      exact congrArg (fun M : Matrix (Fin (n+1)) (Fin (n+1)) ℂ =>
        M.submatrix Fin.succ Fin.succ) hSymm
    obtain ⟨Q, rest, hQL, hQR, hQdiag⟩ := ih D hD
    let e := firstAndTail n
    let top : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ => (value : ℂ)
    have hCblock : C.submatrix e e = Matrix.fromBlocks top 0 0 D := by
      ext i j
      rcases i with i | i <;> rcases j with j | j
      · have hij : i = j := Subsingleton.elim _ _
        simp [e, firstAndTail_left, top, Matrix.submatrix_apply, hColumn, hij]
      · simp [e, firstAndTail_left, firstAndTail_right, Matrix.submatrix_apply, hRow]
      · simp [e, firstAndTail_left, firstAndTail_right, Matrix.submatrix_apply, hColumn]
      · simp [e, firstAndTail_right, D, Matrix.submatrix_apply]
    let P₀ : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ := Matrix.fromBlocks 1 0 0 Q
    have hP₀L : P₀.conjTranspose * P₀ = 1 := by
      simp [P₀, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hQL,
        Matrix.fromBlocks_one]
    have hP₀R : P₀ * P₀.conjTranspose = 1 := by
      simp [P₀, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hQR,
        Matrix.fromBlocks_one]
    let vals : Fin 1 ⊕ Fin n → ℝ := Sum.elim (fun _ => value) rest
    have hP₀diag : P₀ᵀ * C.submatrix e e * P₀ = Matrix.diagonal (fun i => (vals i : ℂ)) := by
      rw [hCblock]
      simp only [P₀, Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
        Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero,
        zero_add, Matrix.mul_one, hQdiag]
      unfold top
      rw [Matrix.fromBlocks_diagonal]
      congr 1
      funext i
      cases i <;> rfl
    let Φ := Matrix.reindexAlgEquiv ℂ ℂ e
    let P := Φ P₀
    have hTranspose (M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) :
        Φ Mᵀ = (Φ M)ᵀ := rfl
    have hAdjoint (M : Matrix (Fin 1 ⊕ Fin n) (Fin 1 ⊕ Fin n) ℂ) :
        Φ M.conjTranspose = (Φ M).conjTranspose := rfl
    have hTransportC : Φ (C.submatrix e e) = C := by
      ext i j
      change C (e (e.symm i)) (e (e.symm j)) = C i j
      simp
    have hPL : P.conjTranspose * P = 1 := by
      simpa only [map_mul, hAdjoint, map_one] using congrArg Φ hP₀L
    have hPR : P * P.conjTranspose = 1 := by
      simpa only [map_mul, hAdjoint, map_one] using congrArg Φ hP₀R
    have hPD : Pᵀ * C * P = Matrix.diagonal (fun i => (vals (e.symm i) : ℂ)) := by
      have hDiagTransport : Φ (Matrix.diagonal (fun i => (vals i : ℂ))) =
          Matrix.diagonal (fun i => (vals (e.symm i) : ℂ)) := by
        change (Matrix.diagonal (fun i : Fin 1 ⊕ Fin n => (vals i : ℂ))).submatrix e.symm e.symm = _
        exact Matrix.submatrix_diagonal_equiv (fun i => (vals i : ℂ)) e.symm
      have h := congrArg Φ hP₀diag
      simpa only [map_mul, hTranspose, hTransportC, hDiagTransport] using h
    have hUL : U.val.conjTranspose * U.val = 1 := Unitary.coe_star_mul_self U
    have hUR : U.val * U.val.conjTranspose = 1 := Unitary.coe_mul_star_self U
    refine ⟨U.val * P, fun i => vals (e.symm i), ?_, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul]
      calc
        _ = P.conjTranspose * (U.val.conjTranspose * U.val) * P := by noncomm_ring
        _ = 1 := by rw [hUL, Matrix.mul_one, hPL]
    · rw [Matrix.conjTranspose_mul]
      calc
        _ = U.val * (P * P.conjTranspose) * U.val.conjTranspose := by noncomm_ring
        _ = 1 := by rw [hPR, Matrix.mul_one, hUR]
    · rw [Matrix.transpose_mul]
      calc
        _ = Pᵀ * C * P := by unfold C; noncomm_ring
        _ = _ := hPD

theorem complex_symmetric_nonnegative_congruence_fin
    (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ) (hA : Aᵀ = A) :
    ∃ (V : Matrix (Fin n) (Fin n) ℂ) (values : Fin n → ℝ),
      (∀ i, 0 ≤ values i) ∧ V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
      Vᵀ * A * V = Matrix.diagonal (fun i => (values i : ℂ)) := by
  obtain ⟨U, r, hUL, hUR, hD⟩ := complex_symmetric_real_diagonal_congruence_fin n A hA
  let p : Fin n → ℂ := fun i => if 0 ≤ r i then 1 else Complex.I
  let P := Matrix.diagonal p
  have hPtranspose : Pᵀ = P := Matrix.diagonal_transpose _
  have hPstar : P.conjTranspose = Matrix.diagonal (fun i => star (p i)) := by
    simp [P, Matrix.diagonal_conjTranspose]
  have hPL : P.conjTranspose * P = 1 := by
    rw [hPstar, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : 0 ≤ r i <;> norm_num [p, hi, Complex.I_sq]
  have hPR : P * P.conjTranspose = 1 := by
    rw [hPstar, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    by_cases hi : 0 ≤ r i <;> norm_num [p, hi, Complex.I_sq]
  refine ⟨U * P, fun i => |r i|, fun i => abs_nonneg _, ?_, ?_, ?_⟩
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = P.conjTranspose * (U.conjTranspose * U) * P := by noncomm_ring
      _ = 1 := by rw [hUL, Matrix.mul_one, hPL]
  · rw [Matrix.conjTranspose_mul]
    calc
      _ = U * (P * P.conjTranspose) * U.conjTranspose := by noncomm_ring
      _ = 1 := by rw [hPR, Matrix.mul_one, hUR]
  · rw [Matrix.transpose_mul, hPtranspose]
    calc
      _ = P * (Uᵀ * A * U) * P := by noncomm_ring
      _ = _ := by
        rw [hD]
        unfold P
        rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        by_cases h : 0 ≤ r i
        · simp [p, h, abs_of_nonneg h]
        · simp only [p, ite_eq_right h, abs_of_neg (lt_of_not_ge h), Complex.ofReal_neg]
          calc
            _ = Complex.I ^ 2 * (r i : ℂ) := by ring
            _ = _ := by rw [Complex.I_sq, neg_one_mul]

private theorem count_value_fiber {K R : Type*} [Fintype K] [DecidableEq R] (w : K → R) (x : R) :
    ((Finset.univ : Finset K).val.map w).count x = Fintype.card {k // w k = x} := by
  classical
  rw [Multiset.count_map, Fintype.card_subtype]
  simp [← Finset.filter_val, eq_comm]

private theorem equiv_of_equal_value_multisets
    {I J R : Type*} [Fintype I] [Fintype J]
    (f : I → R) (g : J → R)
    (h : (Finset.univ : Finset I).val.map f = (Finset.univ : Finset J).val.map g) :
    ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  classical
  have hCard (x : R) : Fintype.card {i // f i = x} = Fintype.card {j // g j = x} := by
    have hx := congrArg (Multiset.count x) h
    rw [count_value_fiber f x, count_value_fiber g x] at hx
    exact hx
  let es (x : R) := Fintype.equivOfCardEq (hCard x)
  exact ⟨Equiv.ofFiberEquiv es, Equiv.ofFiberEquiv_map es⟩

private theorem gram_charpoly_of_real_diagonal_congruence
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I I ℂ) (V : Matrix I J ℂ) (r : J → ℝ)
    (hCard : Fintype.card I = Fintype.card J)
    (hVR : V * V.conjTranspose = 1)
    (hDiag : Vᵀ * A * V = Matrix.diagonal (fun i => (r i : ℂ))) :
    (A.conjTranspose * A).charpoly =
      (Matrix.diagonal (fun i => ((r i ^ 2 : ℝ) : ℂ))).charpoly := by
  let D : Matrix J J ℂ := Matrix.diagonal (fun i => (r i : ℂ))
  have hD : D.conjTranspose = D := by simp [D, Matrix.diagonal_conjTranspose]
  have hVTranspose : (Vᵀ).conjTranspose = V.conjTransposeᵀ := by
    ext i j
    rfl
  have hVUnit : (Vᵀ).conjTranspose * Vᵀ = 1 := by
    rw [hVTranspose, ← Matrix.transpose_mul, hVR, Matrix.transpose_one]
  have hGram : D.conjTranspose * D = V.conjTranspose * (A.conjTranspose * A) * V := by
    change Vᵀ * A * V = D at hDiag
    rw [← hDiag, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
    calc
      _ = V.conjTranspose * A.conjTranspose * ((Vᵀ).conjTranspose * Vᵀ) * A * V := by
        simp only [Matrix.mul_assoc]
      _ = _ := by simp [hVUnit, Matrix.mul_assoc]
  have hSquare : D.conjTranspose * D = Matrix.diagonal (fun i => ((r i ^ 2 : ℝ) : ℂ)) := by
    rw [hD, Matrix.diagonal_mul_diagonal]
    simp [pow_two]
  rw [← hSquare, hGram, Matrix.charpoly_mul_comm_of_le _ _ hCard.le, hCard, Nat.sub_self,
    pow_zero, one_mul, ← Matrix.mul_assoc, hVR, Matrix.one_mul]

private theorem values_multisets_match_spinRadii (ρ : TwoQubitMatrix) (hρ : ρ.PosSemidef)
    (V : Matrix QubitPair (Fin 4) ℂ) (r : Fin 4 → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hVR : V * V.conjTranspose = 1)
    (hDiag : Vᵀ * woottersSymmetricMatrix ρ * V = Matrix.diagonal (fun i => (r i : ℂ))) :
    ∃ e : Fin 4 ≃ QubitPair, ∀ i, spinFlipRadii ρ (e i) = r i := by
  let T := CFC.sqrt ρ * CFC.sqrt (spinFlip ρ)
  have hGram := wootters_gram_eq ρ hρ
  have hChar := gram_charpoly_of_real_diagonal_congruence
    (woottersSymmetricMatrix ρ) V r (by decide) hVR hDiag
  rw [hGram] at hChar
  let hT := Matrix.isHermitian_mul_conjTranspose_self T
  have hRoots : (T * T.conjTranspose).charpoly.roots =
      (Finset.univ : Finset (Fin 4)).val.map (fun i => ((r i ^ 2 : ℝ) : ℂ)) := by
    change (T * T.conjTranspose).charpoly = _ at hChar
    rw [hChar, Matrix.charpoly_diagonal, Polynomial.roots_prod]
    · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
    · exact Finset.prod_ne_zero_iff.mpr (fun i _ => Polynomial.X_sub_C_ne_zero _)
  have hMapped := congrArg (Multiset.map (fun c : ℂ => Real.sqrt c.re))
    (hRoots.symm.trans hT.roots_charpoly_eq_eigenvalues)
  simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re,
    Real.sqrt_sq_eq_abs, abs_of_nonneg (hr _)] at hMapped
  exact equiv_of_equal_value_multisets r (spinFlipRadii ρ) hMapped

theorem wootters_congruence_matches_spin_radii (ρ : TwoQubitMatrix) (hρ : ρ.PosSemidef) :
    ∃ (e : Fin 4 ≃ QubitPair) (V : Matrix QubitPair (Fin 4) ℂ),
      V.conjTranspose * V = 1 ∧ V * V.conjTranspose = 1 ∧
      Vᵀ * woottersSymmetricMatrix ρ * V =
        Matrix.diagonal (fun i => (spinFlipRadii ρ (e i) : ℂ)) := by
  let e₀ : Fin 4 ≃ QubitPair := Fintype.equivOfCardEq (by decide)
  let S := woottersSymmetricMatrix ρ
  let A := S.submatrix e₀ e₀
  have hA : Aᵀ = A := by
    exact congrArg (fun B : TwoQubitMatrix => B.submatrix e₀ e₀)
      (woottersSymmetricMatrix_transpose ρ)
  obtain ⟨U, r, hr, hUL, hUR, hD⟩ := complex_symmetric_nonnegative_congruence_fin 4 A hA
  let V := U.submatrix e₀.symm id
  have hVL : V.conjTranspose * V = 1 := by
    change U.conjTranspose.submatrix (Equiv.refl (Fin 4)) e₀.symm *
      U.submatrix e₀.symm (Equiv.refl (Fin 4)) = 1
    rw [Matrix.submatrix_mul_equiv, hUL, Matrix.submatrix_one_equiv]
  have hVR : V * V.conjTranspose = 1 := by
    change U.submatrix e₀.symm (Equiv.refl (Fin 4)) *
      U.conjTranspose.submatrix (Equiv.refl (Fin 4)) e₀.symm = 1
    rw [Matrix.submatrix_mul_equiv, hUR, Matrix.submatrix_one_equiv]
  have hS : S = A.submatrix e₀.symm e₀.symm := by
    ext i j
    change S i j = S (e₀ (e₀.symm i)) (e₀ (e₀.symm j))
    simp
  have hDiag : Vᵀ * S * V = Matrix.diagonal (fun i => (r i : ℂ)) := by
    change Uᵀ.submatrix (Equiv.refl (Fin 4)) e₀.symm * S *
      U.submatrix e₀.symm (Equiv.refl (Fin 4)) = _
    rw [hS, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv, hD]
    rfl
  obtain ⟨e, he⟩ := values_multisets_match_spinRadii ρ hρ V r hr hVR hDiag
  refine ⟨e, V, hVL, hVR, ?_⟩
  simpa only [he] using hDiag

theorem wishpool_solution : wishpool_target_prop := by
  intro ρ hρ hTrace
  obtain ⟨e, V, hVL, hVR, hDiag⟩ := wootters_congruence_matches_spin_radii ρ hρ
  exact wootters_formula_of_unitary_congruence ρ hρ hTrace e V hVL hVR hDiag

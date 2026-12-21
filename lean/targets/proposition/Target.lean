import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Sqrt

open scoped BigOperators ComplexOrder MatrixOrder CStarAlgebra

noncomputable def giniFromSpectrum {I : Type*} [Fintype I] (spectrum : I → ℝ) : ℝ :=
  1 - ((∑ p : I × I, |spectrum p.1 - spectrum p.2|) / 2) / ((Fintype.card I : ℝ) - 1)

noncomputable def rectangularTraceNorm {I J : Type*} [Fintype I] [Fintype J]
    [DecidableEq I] (A : Matrix I J ℂ) : ℝ :=
  ∑ i, Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self A).eigenvalues i)

noncomputable def pureGini {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (C : Matrix A B ℂ) : ℝ :=
  if Fintype.card A ≤ Fintype.card B then
    giniFromSpectrum (Matrix.isHermitian_mul_conjTranspose_self C).eigenvalues
  else
    giniFromSpectrum (Matrix.isHermitian_mul_conjTranspose_self C.conjTranspose).eigenvalues

def normalizedBranch {A B : Type*} [Fintype A] [Fintype B]
    (C : Matrix A B ℂ) : Prop :=
  (∑ a, ∑ b, Complex.normSq (C a b)) = 1

def branchDensity {A B : Type*} (C : Matrix A B ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => C i.1 i.2 * star (C j.1 j.2)

def giniEnsembleCosts {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : Set ℝ :=
  { cost | ∃ (n : ℕ) (w : Fin n → ℝ) (C : Fin n → Matrix A B ℂ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧ (∀ i, normalizedBranch (C i)) ∧
    (∀ a b, (∑ i, (w i : ℂ) * branchDensity (C i) a b) = ρ a b) ∧
    cost = ∑ i, w i * pureGini (C i) }

noncomputable def mixedGini {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf (giniEnsembleCosts ρ)

def partialTransposeA {A B : Type*} (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × B) (A × B) ℂ :=
  fun i j => ρ (j.1, i.2) (i.1, j.2)

def realignment {A B : Type*} (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × A) (B × B) ℂ :=
  fun i j => ρ (i.1, j.1) (i.2, j.2)

noncomputable def giniLowerFunction (d : ℕ) (x : ℝ) : ℝ :=
  1 - Real.sqrt (1 - ((x - 1) / ((d : ℝ) - 1))^2)

noncomputable def bellBranch (b : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j =>
    (1 / (Real.sqrt 2 : ℂ)) *
      if b = 0 then (if i = j then 1 else 0)
      else if b = 1 then (if i = j then (if i = 0 then 1 else -1) else 0)
      else if b = 2 then (if i ≠ j then 1 else 0)
      else (if i ≠ j then (if i = 0 then 1 else -1) else 0)

noncomputable def bellDiagonalState (p : Fin 4 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun a b => ∑ j, (p j : ℂ) * branchDensity (bellBranch j) a b

noncomputable def bellMaxProbability (p : Fin 4 → ℝ) : ℝ :=
  max (max (p 0) (p 1)) (max (p 2) (p 3))

noncomputable def concurrenceCosts (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : Set ℝ :=
  {cost | ∃ (n : ℕ) (weights : Fin n → ℝ) (C : Fin n → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i, 0 ≤ weights i) ∧ (∑ i, weights i) = 1 ∧ (∀ i, normalizedBranch (C i)) ∧
    (∀ a b, (∑ i, (weights i : ℂ) * branchDensity (C i) a b) = ρ a b) ∧
    cost = ∑ i, weights i * (2 * ‖(C i).det‖) }

noncomputable def twoQubitConcurrence (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) : ℝ :=
  sInf (concurrenceCosts ρ)

def pauliYMatrix : Matrix (Fin 2) (Fin 2) ℂ :=
  fun i j => if i = j then 0 else if i = 0 then -Complex.I else Complex.I

def spinFlipOperator : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j => pauliYMatrix i.1 j.1 * pauliYMatrix i.2 j.2

def spinFlip (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  spinFlipOperator * ρ.map star * spinFlipOperator

noncomputable def spinFlipRadii (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    (Fin 2 × Fin 2) → ℝ :=
  let R := CFC.sqrt ρ * CFC.sqrt (spinFlip ρ)
  fun i => Real.sqrt ((Matrix.isHermitian_mul_conjTranspose_self R).eigenvalues i)

noncomputable def maximumRadius (r : (Fin 2 × Fin 2) → ℝ) : ℝ :=
  max (max (r (0,0)) (r (0,1))) (max (r (1,0)) (r (1,1)))

def wishpool_target_prop : Prop :=
  ∀ ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ,
    ρ.PosSemidef → Matrix.trace ρ = 1 →
    let r := spinFlipRadii ρ
    twoQubitConcurrence ρ = max 0 (2 * maximumRadius r - ∑ i, r i)

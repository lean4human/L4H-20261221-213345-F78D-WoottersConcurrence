# Wootters formula for two-qubit concurrence

## Original statement

For every two-qubit density matrix $\rho$, its convex-roof concurrence equals $\max(0,r_1-r_2-r_3-r_4)$, where the $r_i$ are the decreasingly ordered square roots of the eigenvalues of $\rho\widetilde\rho$, and $\widetilde\rho=(Y\otimes Y)\overline\rho(Y\otimes Y)$.

## Source or original work

Xue Yang, Yun-Tong Xu, Shao-Ming Fei, Ming-Xing Luo, Quantifying Entanglement Structure via Schmidt Uniformity: A Gini-Based Approach, arXiv first version, December 18, 2026. Page 7, Section III, Example 3, Wootters concurrence formula.

## Definitions and assumptions

Concurrence of a pure branch is twice the absolute value of the determinant of its coefficient matrix. Mixed concurrence is its finite convex roof. The roots are computed as singular values of the product of the positive square roots of the density and spin-flipped density. The maximum root is used to express the decreasing-order formula.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section III. Lower bound on the Gini-Uniformity entanglement

https://arxiv.org/pdf/2612.30566v1

Paper 6b2971476e4c0d5aa85e2327 / 22 / trace-norm-lower-bound

SHA-256: eb01477c336868de2bd72a352e32ab1c2e91d8b16478320655b9320af2c6bb65

Page 7, Section III, Example 3, Wootters concurrence formula

The concurrence is then given by $C(\rho)=\max\{0,\lambda_1-\lambda_2-\lambda_3-\lambda_4\}$.

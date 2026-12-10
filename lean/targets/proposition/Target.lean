import Mathlib

-- Source §1: $\mathcal M(E)=\{A\in\R^{n\times n}:a_{ij}\ne0 \iff (i,j)\in E\}$ (exact support).
def KOHasExactSupport {n : ℕ} (E : Finset (Fin n × Fin n)) (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j, A i j ≠ 0 ↔ (i, j) ∈ E

-- "has eigenvalue 1" is encoded, as in the source proof, by $\det(I-A)=0$.
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (E : Finset (Fin n × Fin n)), (∃ r : Fin n, (r, r) ∈ E) →
    ∃ A : Matrix (Fin n) (Fin n) ℝ, KOHasExactSupport E A ∧ (1 - A).det = 0

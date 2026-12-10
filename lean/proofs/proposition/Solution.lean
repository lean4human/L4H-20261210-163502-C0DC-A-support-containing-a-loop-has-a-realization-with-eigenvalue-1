import Target

open Matrix Filter Set
open scoped Topology

theorem wishpool_solution : wishpool_target_prop := by
  intro n E hE
  obtain ⟨r, hr⟩ := hE
  let N : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if (i, j) ∈ E ∧ (i, j) ≠ (r, r) then 1 else 0
  let M (e : ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 - e • N
  let row : Fin n → ℝ := (1 : Matrix (Fin n) (Fin n) ℝ) r
  let u (e : ℝ) := (M e).det
  let v (e : ℝ) := ((M e).updateRow r row).det
  have hM : Continuous M := continuous_const.sub (continuous_id.smul continuous_const)
  have hu : Continuous u := hM.matrix_det
  have hv : Continuous v := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    by_cases h : i = r
    · subst i
      simpa only [updateRow_self] using (continuous_const : Continuous fun _ : ℝ => row j)
    · simp only [updateRow_ne h]
      exact (continuous_apply j).comp ((continuous_apply i).comp hM)
  have hu0 : u 0 = 1 := by simp [u, M]
  have hv0 : v 0 = 1 := by
    have hrow : (1 : Matrix (Fin n) (Fin n) ℝ).updateRow r row = 1 := by
      ext i j
      by_cases h : i = r
      · subst i
        simp [row]
      · simp [h]
    simp [v, M, hrow]
  have heu : ∀ᶠ e in 𝓝 (0 : ℝ), u e ≠ 0 :=
    hu.continuousAt.eventually_ne (by rw [hu0]; exact one_ne_zero)
  have hev : ∀ᶠ e in 𝓝 (0 : ℝ), v e ≠ 0 :=
    hv.continuousAt.eventually_ne (by rw [hv0]; exact one_ne_zero)
  have hpos : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e :=
    self_mem_nhdsWithin
  obtain ⟨e, he, heu', hev'⟩ :=
    (hpos.and ((heu.and hev).filter_mono nhdsWithin_le_nhds)).exists
  let t := u e / v e
  have ht : t ≠ 0 := div_ne_zero heu' hev'
  let A : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if (i, j) = (r, r) then t else e * N i j
  refine ⟨A, ?_, ?_⟩
  · intro i j
    by_cases hij : (i, j) = (r, r)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij
      simp [A, ht, hr]
    · change (if (i, j) = (r, r) then t else e *
        (if (i, j) ∈ E ∧ (i, j) ≠ (r, r) then 1 else 0)) ≠ 0 ↔ (i, j) ∈ E
      rw [ite_eq_right hij]
      by_cases hE' : (i, j) ∈ E
      · rw [ite_eq_left ⟨hE', hij⟩, mul_one]
        simp [hE', he.ne']
      · rw [ite_eq_right (fun hh => hE' hh.1), mul_zero]
        simp [hE']
  · have hupdate : 1 - A = (M e).updateRow r (M e r + (-t) • row) := by
      ext i j
      by_cases hi : i = r
      · subst i
        by_cases hj : j = r
        · subst j
          simp [A, M, N, row, sub_eq_add_neg]
        · simp [A, M, row, hj, Ne.symm hj]
      · simp [A, M, hi]
    have hself : (M e).updateRow r (M e r) = M e := by
      ext i j
      by_cases h : i = r
      · subst i
        simp
      · simp [h]
    rw [hupdate, det_updateRow_add, hself, det_updateRow_smul]
    change u e + -t * v e = 0
    rw [neg_mul, show t * v e = u e from div_mul_cancel₀ (u e) hev', add_neg_cancel]

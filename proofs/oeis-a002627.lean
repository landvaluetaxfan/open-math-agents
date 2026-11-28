import OMAStatements.S_oeis_a002627

theorem OMA.solution : type_of% @OMA.S_oeis_a002627.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
  simp only [OMA.S_oeis_a002627.a]
  push_cast
  ring

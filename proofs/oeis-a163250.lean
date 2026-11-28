import OMAStatements.S_oeis_a163250

theorem OMA.solution : type_of% @OMA.S_oeis_a163250.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  rw [show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
  have h := Nat.fib_add_two (n := m + 7)
  simp only [OMA.S_oeis_a163250.a, show m + 3 + 6 = m + 7 + 2 by omega,
    show m + 2 + 6 = m + 7 + 1 by omega, show m + 1 + 6 = m + 7 by omega, h]
  push_cast
  ring

import Mathlib

-- Enumerate the integers by absolute value, with positive values first on ties.
private def a393434Unrank (r : ℕ) : ℤ := if r % 2 = 1 then (((r + 1) / 2 : ℕ) : ℤ) else -((r / 2 : ℕ) : ℤ)

-- The distance must be k! for a positive natural number k.
private def a393434IsFactorial (d : ℕ) : Prop := ∃ k : ℕ, 1 ≤ k ∧ d = Nat.factorial k

private def a393434Rank (z : ℤ) : ℕ := if 0 < z then 2 * z.toNat - 1 else 2 * (-z).toNat

private theorem a393434UnrankRank (z : ℤ) : a393434Unrank (a393434Rank z) = z := by
  by_cases hz : 0 < z
  · simp only [a393434Rank, if_pos hz, a393434Unrank]
    have ht : (z.toNat : ℤ) = z := Int.toNat_of_nonneg (by omega)
    have hp : 0 < z.toNat := by omega
    have hm : (2 * z.toNat - 1) % 2 = 1 := by omega
    rw [if_pos hm]
    have hd : (2 * z.toNat - 1 + 1) / 2 = z.toNat := by omega
    rw [hd, ht]
  · simp only [a393434Rank, if_neg hz, a393434Unrank]
    have ht : ((-z).toNat : ℤ) = -z := Int.toNat_of_nonneg (by omega)
    have hm : (2 * (-z).toNat) % 2 ≠ 1 := by omega
    rw [if_neg hm]
    have hd : 2 * (-z).toNat / 2 = (-z).toNat := by omega
    rw [hd, ht]
    omega

private theorem a393434AbsLeSum (l : List ℤ) (z : ℤ) (hz : z ∈ l) :
    z.natAbs ≤ (l.map Int.natAbs).sum := by
  induction l with
  | nil => simp at hz
  | cons x l ih =>
      simp only [List.mem_cons] at hz
      simp only [List.map_cons, List.sum_cons]
      rcases hz with rfl | hz
      · omega
      · have := ih hz
        omega

private theorem a393434ExistsNext (l : List ℤ) (c : ℤ) :
    ∃ r, a393434Unrank r ∉ l ∧ a393434IsFactorial (c - a393434Unrank r).natAbs := by
  let N := (l.map Int.natAbs).sum + c.natAbs + 2
  let z : ℤ := c + (Nat.factorial N : ℤ)
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hf := Nat.self_le_factorial N
  have hc := Int.natCast_natAbs c
  have hz : (l.map Int.natAbs).sum < z := by dsimp [z, N] at *; omega
  refine ⟨a393434Rank z, ?_, ?_⟩
  · rw [a393434UnrankRank]
    intro hm
    have hb := a393434AbsLeSum l z hm
    have ha := Int.natCast_natAbs z
    omega
  · rw [a393434UnrankRank]
    refine ⟨N, hN, ?_⟩
    have hd : c - z = -(Nat.factorial N : ℤ) := by dsimp [z]; omega
    rw [hd]
    simp

-- Choose the first eligible integer in the enumeration.
private noncomputable def a393434Next (l : List ℤ) (c : ℤ) : ℤ := by
  classical exact a393434Unrank (Nat.find (a393434ExistsNext l c))

-- The history is stored newest first, starting with zero.
private noncomputable def a393434Terms : ℕ → List ℤ
  | 0 => [0]
  | n + 1 => a393434Next (a393434Terms n) ((a393434Terms n).headD 0) :: a393434Terms n

private noncomputable def a393434Term (n : ℕ) : ℤ := (a393434Terms n).headD 0

-- Every integer occurs in OEIS A393434.
def wishpool_target_prop : Prop := ∀ z : ℤ, ∃ n : ℕ, a393434Term n = z

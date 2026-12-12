-- trureturing-ref: 4d129b0d1a72da9680c7109263cfb6d6f8742c90
import Target
import D5.S3.Combinatorics.Permutation.FactorialHeraclitusTransform

open private a393434Term a393434Terms a393434Next from Target
open D5.S3.Combinatorics.Permutation.FactorialHeraclitusTransform

private theorem a393434Next_eq (l : List ℤ) (c : ℤ) :
    a393434Next l c = next l c := by
  rfl

private theorem a393434Terms_eq (n : ℕ) : a393434Terms n = terms n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [a393434Terms, terms, a393434Next_eq, ih]

theorem wishpool_solution : wishpool_target_prop := by
  intro z
  obtain ⟨n, hn⟩ := result z
  refine ⟨n, ?_⟩
  change (a393434Terms n).headD 0 = z
  rw [a393434Terms_eq]
  exact hn

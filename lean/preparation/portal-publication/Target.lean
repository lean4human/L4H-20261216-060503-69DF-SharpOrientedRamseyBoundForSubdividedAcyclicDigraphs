import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

abbrev ramseySubdivisionVertex (n m : ℕ) (internal : Fin m → ℕ) :=
  Sum (Fin n) (Σ a : Fin m, Fin (internal a))

def ramseySubdivisionWalkVertex {n m : ℕ} {internal : Fin m → ℕ}
    (src dst : Fin m → Fin n) (arc : Fin m) (j : ℕ) :
    ramseySubdivisionVertex n m internal :=
  if j = 0 then Sum.inl (src arc)
  else if h : j - 1 < internal arc then Sum.inr ⟨arc, ⟨j - 1, h⟩⟩
  else Sum.inl (dst arc)

def ramseyIsTournament {N : ℕ} (orient : Fin N → Fin N → Prop) : Prop :=
  (∀ a, ¬ orient a a) ∧ (∀ a b, a ≠ b → (orient a b ↔ ¬ orient b a))

def ramseyContainsSubdivision {n m N : ℕ} (internal : Fin m → ℕ)
    (src dst : Fin m → Fin n) (orient : Fin N → Fin N → Prop) : Prop :=
  ∃ embed : ramseySubdivisionVertex n m internal ↪ Fin N,
    ∀ (arc : Fin m) (j : ℕ), j < internal arc + 1 →
      orient (embed (ramseySubdivisionWalkVertex src dst arc j))
        (embed (ramseySubdivisionWalkVertex src dst arc (j + 1)))

def wishpool_target_prop : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ,
    ∀ (n m : ℕ) (internal : Fin m → ℕ) (src dst : Fin m → Fin n),
      (∀ arc, 1 ≤ internal arc) → (∀ arc, src arc < dst arc) →
      let total := n + Finset.univ.sum internal
      n₀ ≤ total →
      ∃ N : ℕ, (N : ℝ) ≤ (4 + ε) * (total : ℝ) ∧
        ∀ orient : Fin N → Fin N → Prop, ramseyIsTournament orient →
          ramseyContainsSubdivision internal src dst orient

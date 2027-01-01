import Mathlib

namespace OrientedRamsey

private theorem chain_perm_of_tournament {α : Type*}
    (R : α → α → Prop) [DecidableRel R]
    (tournament : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x))
    (l : List α) (distinct : l.Nodup) :
    ∃ route : List α, route.Perm l ∧ route.IsChain R := by
  induction l with
  | nil => exact ⟨[], .nil, .nil⟩
  | cons a rest step =>
    obtain ⟨avoids, distinctRest⟩ := List.nodup_cons.mp distinct
    obtain ⟨route, reordered, chain⟩ := step distinctRest
    let p (x : α) : Bool := decide (R x a)
    let before := route.takeWhile p
    let after := route.dropWhile p
    have split : before ++ after = route := List.takeWhile_append_dropWhile
    have leftChain := (show (before ++ after).IsChain R by rwa [split])
    have beforeA : ∀ x ∈ before.getLast?, R x a := by
      intro x hx
      have hx' : x ∈ before := List.mem_of_mem_getLast? hx
      have trueAtX : p x := List.mem_takeWhile_imp (p := p) (l := route) hx'
      exact of_decide_eq_true trueAtX
    have afterA : ∀ y ∈ after.head?, R a y := by
      intro y hy
      have ym : y ∈ route := by
        rw [← split]
        exact List.mem_append_right _ (List.mem_of_mem_head? hy)
      have ay : a ≠ y := fun same => avoids (same ▸ reordered.mem_iff.mp ym)
      apply (tournament a y ay).mpr
      intro ya
      have hlen : 0 < after.length := by
        cases h : after with
        | nil => simp [h] at hy
        | cons => simp
      have first : after[0] = y := by
        rwa [List.head?_eq_getElem?, List.getElem?_eq_getElem hlen,
          Option.mem_some_iff] at hy
      have h : ¬ (p after[0]) := List.dropWhile_get_zero_not p route hlen
      rw [first] at h
      exact h (decide_eq_true ya)
    refine ⟨before ++ a :: after, ?_, ?_⟩
    · exact (List.perm_middle.trans (split ▸ reordered.cons a))
    · exact leftChain.left_of_append.append (leftChain.right_of_append.cons afterA)
        (fun x hx y hy => by
          have eq : a = y := by simpa only [List.head?_cons, Option.mem_some_iff] using hy
          exact eq ▸ beforeA x hx)

theorem finite_tournament_path {n : ℕ} (R : Fin n → Fin n → Prop)
    (tournament : ∀ x y, x ≠ y → (R x y ↔ ¬ R y x)) :
    ∃ f : Fin n ↪ Fin n, ∀ (j : ℕ) (hj : j + 1 < n),
      R (f ⟨j, by omega⟩) (f ⟨j + 1, hj⟩) := by
  classical
  let vertices := List.finRange n
  obtain ⟨route, perm, chain⟩ := chain_perm_of_tournament R tournament vertices
    (List.nodup_finRange n)
  have length : route.length = n := by simpa [vertices] using perm.length_eq
  have distinct := perm.nodup_iff.mpr (List.nodup_finRange n)
  let indexing : Fin n ↪ Fin route.length := (finCongr length.symm).toEmbedding
  let atIndex : Fin route.length ↪ Fin n := ⟨route.get, distinct.injective_get⟩
  refine ⟨indexing.trans atIndex, ?_⟩
  intro j hj
  exact chain.getElem j (by omega)

end OrientedRamsey

import Mathlib
import Target

open scoped BigOperators

namespace OrientedRamsey

universe u v

/-- When each component embeds in every tournament of a prescribed size,
the components can use disjoint sets of vertices in the host tournament. -/
theorem embed_disjoint_components {ι : Type u} [Fintype ι]
    {V : ι → Type v} (arc : (i : ι) → V i → V i → Prop) (capacity : ι → ℕ)
    (localEmbedding : ∀ i (T : Fin (capacity i) → Fin (capacity i) → Prop),
      ramseyIsTournament T → ∃ f : V i ↪ Fin (capacity i),
        ∀ a b, arc i a b → T (f a) (f b))
    {N : ℕ} (fits : (∑ i, capacity i) ≤ N)
    (T : Fin N → Fin N → Prop) (tournament : ramseyIsTournament T) :
    ∃ f : (Σ i, V i) ↪ Fin N,
      ∀ i a b, arc i a b → T (f ⟨i, a⟩) (f ⟨i, b⟩) := by
  classical
  have cardFits : Fintype.card (Σ i, Fin (capacity i)) ≤ N := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using fits
  let seats : (Σ i, Fin (capacity i)) ↪ Fin N :=
    (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb cardFits)
  let place (i : ι) (x : Fin (capacity i)) := seats ⟨i, x⟩
  have restricted (i : ι) : ramseyIsTournament (fun a b => T (place i a) (place i b)) := by
    refine ⟨fun a => tournament.1 (place i a), fun a b h => tournament.2 _ _ ?_⟩
    intro equal
    apply h
    simpa using seats.injective equal
  choose embedding preserve using fun i => localEmbedding i _ (restricted i)
  let maps : (Σ i, V i) ↪ (Σ i, Fin (capacity i)) :=
    Function.Embedding.sigmaMap (Function.Embedding.refl ι) fun i => embedding i
  exact ⟨maps.trans seats, fun i a b edge => preserve i a b edge⟩

end OrientedRamsey

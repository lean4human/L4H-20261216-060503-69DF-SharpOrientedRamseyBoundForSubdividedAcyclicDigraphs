import ComponentPacking
import FiniteTournamentPath

open Finset

namespace OrientedRamsey

private theorem tournament_has_large_outSet {V : Type*} [Fintype V] [Nonempty V]
    (T : V → V → Prop) [DecidableRel T]
    (loopless : ∀ x, ¬ T x x)
    (tournament : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (need : ℕ)
    (enough : 2 * need ≤ Fintype.card V) :
    ∃ x, need ≤ (univ.filter (T x)).card := by
  classical
  let w (x y : V) : ℕ := if T x y then 1 else 0
  have point (x y) : w x y + w y x = if y = x then 0 else 1 := by
    rcases eq_or_ne y x with rfl | unequal
    · simp [w, loopless]
    by_cases forward : T x y
    · simp [w, unequal, forward, (tournament x y unequal.symm).mp forward]
    · have backward : T y x := by
        by_contra h
        exact forward ((tournament x y unequal.symm).mpr h)
      simp [w, unequal, forward, backward]
  have oneRow (x) : (∑ y, (w x y + w y x)) = Fintype.card V - 1 := by
    rw [← sum_erase_add _ _ (mem_univ x)]
    have away : ∑ y ∈ univ.erase x, (w x y + w y x) = ∑ _y ∈ univ.erase x, (1 : ℕ) :=
      sum_congr rfl fun y hy => by simp [point, (mem_erase.mp hy).1]
    rw [away, point x x]
    simp
  have total : 2 * (∑ x, (univ.filter (T x)).card) =
      Fintype.card V * (Fintype.card V - 1) := by
    have count (x) : (univ.filter (T x)).card = ∑ y, w x y := by
      exact (card_filter _ _)
    simp only [count, two_mul]
    nth_rw 2 [Finset.sum_comm]
    rw [← sum_add_distrib]
    simp [← sum_add_distrib, oneRow]
  by_contra! small
  let n := Fintype.card V
  have npos : 0 < n := Fintype.card_pos
  change 2 * need ≤ n at enough
  obtain ⟨x⟩ := ‹Nonempty V›
  have needPos : 0 < need := lt_of_le_of_lt (Nat.zero_le _) (small x)
  have sums : (∑ x, (univ.filter (T x)).card) ≤ n * (need - 1) := by
    calc
      _ ≤ ∑ _x : V, (need - 1) :=
        sum_le_sum fun x _ => by have := small x; omega
      _ = _ := by simp [n]
  have h : n * (n - 1) ≤ n * (2 * (need - 1)) := by
    calc
      _ = 2 * (∑ x, (univ.filter (T x)).card) := total.symm
      _ ≤ 2 * (n * (need - 1)) := Nat.mul_le_mul_left _ sums
      _ = _ := by ring
  have h' : n - 1 ≤ 2 * (need - 1) := Nat.le_of_mul_le_mul_left h npos
  omega


private theorem reversal_is_tournament {V : Type*} (T : V → V → Prop)
    (tournament : ∀ a b, a ≠ b → (T a b ↔ ¬ T b a)) :
    ∀ a b, a ≠ b → (T b a ↔ ¬ T a b) := by
  intro a b different
  exact tournament b a different.symm

private theorem pack_paths {ι α : Type*} [Fintype ι] [Fintype α]
    (length : ι → ℕ) (enough : (∑ i, length i) ≤ Fintype.card α)
    (T : α → α → Prop) (loopless : ∀ a, ¬ T a a)
    (tournament : ∀ a b, a ≠ b → (T a b ↔ ¬ T b a)) :
    ∃ p : (Σ i, Fin (length i)) ↪ α,
      ∀ i (j : ℕ) (hj : j + 1 < length i),
        T (p ⟨i, ⟨j, by omega⟩⟩) (p ⟨i, ⟨j + 1, hj⟩⟩) := by
  classical
  let encode := Fintype.equivFin α
  let host (u v : Fin (Fintype.card α)) := T (encode.symm u) (encode.symm v)
  have hostTournament : ramseyIsTournament host :=
    ⟨fun x => loopless _, fun x y neq => tournament _ _
      (fun h => neq (encode.symm.injective h))⟩
  let step (i : ι) (a b : Fin (length i)) := b.val = a.val + 1
  have packOne (i : ι) (U : Fin (length i) → Fin (length i) → Prop)
      (hU : ramseyIsTournament U) :
      ∃ f : Fin (length i) ↪ Fin (length i), ∀ a b, step i a b → U (f a) (f b) := by
    obtain ⟨f, follows⟩ := finite_tournament_path U hU.2
    refine ⟨f, ?_⟩
    intro a b hab
    have h : a.val + 1 < length i := hab ▸ b.isLt
    have b_eq : (⟨a.val + 1, h⟩ : Fin (length i)) = b := Fin.ext hab.symm
    rw [← b_eq]
    exact follows a.val h
  obtain ⟨p, respects⟩ := embed_disjoint_components step length packOne enough host hostTournament
  exact ⟨p.trans encode.symm.toEmbedding, fun i j hj => respects i ⟨j, by omega⟩ ⟨j+1,hj⟩ rfl⟩

/-- Pack any family of directed paths into the in-neighbours of a shared sink.
The number of vertices on the paths is at most half the size of the host. -/
theorem tournament_paths_to_sink {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    (length : ι → ℕ) (enough : 2 * (∑ i, length i) ≤ Fintype.card α)
    (T : α → α → Prop) (loopless : ∀ a, ¬ T a a)
    (tournament : ∀ a b, a ≠ b → (T a b ↔ ¬ T b a)) :
    ∃ sink : α, ∃ p : (Σ i, Fin (length i)) ↪ α,
      (∀ x, T (p x) sink) ∧
      ∀ i (j : ℕ) (hj : j + 1 < length i),
        T (p ⟨i, ⟨j, by omega⟩⟩) (p ⟨i, ⟨j + 1, hj⟩⟩) := by
  classical
  obtain ⟨sink, ample⟩ := tournament_has_large_outSet (fun a b => T b a)
    loopless (reversal_is_tournament T tournament) (∑ i, length i) enough
  let predecessors := univ.filter fun u => T u sink
  have fits : (∑ i, length i) ≤ Fintype.card ↥predecessors := by
    rw [Fintype.card_coe]
    exact ample
  let restricted (a b : ↥predecessors) := T a b
  have subLoop (a : ↥predecessors) : ¬ restricted a a := loopless a
  have subTournament (a b : ↥predecessors) (ne : a ≠ b) :
      restricted a b ↔ ¬ restricted b a :=
    tournament a b (fun h => ne (Subtype.ext h))
  obtain ⟨p, goes⟩ := pack_paths length fits restricted subLoop subTournament
  exact ⟨sink, p.trans (Function.Embedding.subtype _),
    fun x => (mem_filter.mp (p x).property).2, goes⟩


/-- One leaf and the disjoint directed paths ending at it. -/
abbrev BranchVertex {ι : Type*} (length : ι → ℕ) := Option (Σ i, Fin (length i))

/-- Edges internal to a branch of an out-star after subdivision. -/
inductive BranchArc {ι : Type*} (length : ι → ℕ) :
    BranchVertex length → BranchVertex length → Prop
  | along (i : ι) (j : ℕ) (hj : j + 1 < length i) :
      BranchArc length (some ⟨i, ⟨j, by omega⟩⟩) (some ⟨i, ⟨j + 1, hj⟩⟩)
  | endOfPath (i : ι) (j : Fin (length i)) (last : j.val + 1 = length i) :
      BranchArc length (some ⟨i, j⟩) none

private def addOutside {α β : Type*} (p : α ↪ β) (point : β)
    (outside : ∀ x, p x ≠ point) : Option α ↪ β :=
  ⟨fun x => x.elim point p, by
    intro a b same
    cases a <;> cases b
    · rfl
    · exact (outside _ same.symm).elim
    · exact (outside _ same).elim
    · exact congrArg some (p.injective same)⟩


private theorem card_small_outSet {V : Type*} [Fintype V]
    (T : V → V → Prop) [DecidableRel T]
    (loopless : ∀ x, ¬ T x x)
    (tournament : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (need : ℕ) :
    (univ.filter fun x => (univ.filter (T x)).card < need).card ≤ 2 * need := by
  classical
  let small := univ.filter fun x => (univ.filter (T x)).card < need
  by_contra! large
  change 2 * need < small.card at large
  let _ : Nonempty ↥small := (card_pos.mp (by omega : 0 < small.card)).coe_sort
  let U (a b : ↥small) := T a b
  let _ : DecidableRel U := fun a b => inferInstanceAs (Decidable (T a.val b.val))
  have enough : 2 * need ≤ Fintype.card ↥small := by
    rw [Fintype.card_coe]
    omega
  obtain ⟨x, many⟩ := tournament_has_large_outSet U
    (fun a => loopless a) (fun a b ne => tournament a b (fun h => ne (Subtype.ext h))) need enough
  have card_le : (univ.filter (U x)).card ≤ (univ.filter (T x.val)).card := by
    refine Finset.card_le_card_of_injOn (fun y : ↥small => y.val) ?_ ?_
    · intro y hy
      exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hy).2⟩
    · exact fun _ _ _ _ eq => Subtype.ext eq
  exact (not_lt_of_ge (many.trans card_le)) (mem_filter.mp x.property).2

private theorem tournament_has_large_in_and_out_sets {V : Type*} [Fintype V]
    (T : V → V → Prop) [DecidableRel T]
    (loopless : ∀ x, ¬ T x x)
    (tournament : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x))
    (outNeed inNeed : ℕ) (enough : 2 * (outNeed + inNeed) + 1 ≤ Fintype.card V) :
    ∃ center, outNeed ≤ (univ.filter (T center)).card ∧
      inNeed ≤ (univ.filter fun v => T v center).card := by
  classical
  let smallOut := univ.filter fun x => (univ.filter (T x)).card < outNeed
  let smallIn := univ.filter fun x => (univ.filter fun v => T v x).card < inNeed
  have outBound : smallOut.card ≤ 2 * outNeed :=
    card_small_outSet T loopless tournament outNeed
  have inBound : smallIn.card ≤ 2 * inNeed :=
    card_small_outSet (fun a b => T b a) loopless
      (reversal_is_tournament T tournament) inNeed
  by_contra! none
  have covered : (univ : Finset V) ⊆ smallOut ∪ smallIn := by
    intro x _
    rcases le_or_gt outNeed (univ.filter (T x)).card with good | bad
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, none x good⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, bad⟩)
  have h := (Finset.card_le_card covered).trans (Finset.card_union_le smallOut smallIn)
  rw [Finset.card_univ] at h
  omega

private theorem branches_in_outNeighbors {B V : Type*} [Fintype B] [Fintype V]
    (A : B → Type*) [∀ b, Fintype (A b)] (length : (b : B) → A b → ℕ)
    (T : V → V → Prop) [DecidableRel T] (loopless : ∀ x, ¬ T x x)
    (tournament : ∀ x y, x ≠ y → (T x y ↔ ¬ T y x)) (center : V)
    (ample : (∑ b : B, (2 * (∑ a, length b a) + 1)) ≤ (univ.filter (T center)).card) :
    ∃ p : (Σ b, BranchVertex (length b)) ↪ V,
      (∀ u, T center (p u)) ∧
      (∀ b x y, BranchArc (length b) x y → T (p ⟨b, x⟩) (p ⟨b, y⟩)) := by
  classical
  let capacity (b : B) := 2 * (∑ a, length b a) + 1
  let available := univ.filter (T center)
  let index := Fintype.equivFin ↥available
  let place (j : Fin (Fintype.card ↥available)) : V := (index.symm j).val
  let host (j k : Fin (Fintype.card ↥available)) := T (place j) (place k)
  have hostTournament : ramseyIsTournament host := by
    refine ⟨fun a => loopless _, fun a b ne => tournament _ _ ?_⟩
    exact fun equal => ne (index.symm.injective (Subtype.ext equal))
  have fits : (∑ b, capacity b) ≤ Fintype.card ↥available := by
    rw [Fintype.card_coe]
    exact ample
  have localEmbedding (b : B) (S : Fin (capacity b) → Fin (capacity b) → Prop)
      (isTournament : ramseyIsTournament S) :
      ∃ f : BranchVertex (length b) ↪ Fin (capacity b),
        ∀ x y, BranchArc (length b) x y → S (f x) (f y) := by
    let _ : Nonempty (Fin (capacity b)) := ⟨⟨0, by simp [capacity]⟩⟩
    have fitsLeaf : 2 * (∑ a, length b a) ≤ Fintype.card (Fin (capacity b)) := by
      rw [Fintype.card_fin]
      exact Nat.le_succ _
    obtain ⟨sink, q, toSink, paths⟩ :=
      tournament_paths_to_sink (length b) fitsLeaf S isTournament.1 isTournament.2
    let f := addOutside q sink (fun x h => isTournament.1 sink (h ▸ toSink x))
    refine ⟨f, ?_⟩
    intro x y edge
    cases edge with
    | along i j hj => exact paths i j hj
    | endOfPath i j _ => exact toSink ⟨i, j⟩
  obtain ⟨g, branches⟩ :=
    embed_disjoint_components (fun b => BranchArc (length b)) capacity localEmbedding fits
      host hostTournament
  let g' : (Σ b, BranchVertex (length b)) ↪ V :=
    (g.trans index.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have centerArcs (u : Σ b, BranchVertex (length b)) : T center (g' u) :=
    (mem_filter.mp (index.symm (g u)).property).2
  exact ⟨g', centerArcs, branches⟩

/-- Subdivided out-stars with parallel arcs have an embedding using a budget of
four vertices per internal vertex, two per leaf, and one for the centre.
The sum in the budget includes each arc of each branch separately. -/
theorem out_star_subdivision {B : Type*} [Fintype B]
    (A : B → Type*) [∀ b, Fintype (A b)] (length : (b : B) → A b → ℕ)
    {N : ℕ} (enough : 2 * (∑ b : B, (2 * (∑ a, length b a) + 1)) + 1 ≤ N)
    (T : Fin N → Fin N → Prop) (tournament : ramseyIsTournament T) :
    ∃ p : Option (Σ b, BranchVertex (length b)) ↪ Fin N,
      (∀ u, T (p none) (p (some u))) ∧
      (∀ b x y, BranchArc (length b) x y → T (p (some ⟨b, x⟩)) (p (some ⟨b, y⟩))) := by
  classical
  let capacity (b : B) := 2 * (∑ a, length b a) + 1
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  have enoughNeighbors : 2 * (∑ b, capacity b) ≤ Fintype.card (Fin N) := by
    rw [Fintype.card_fin]
    exact le_trans (Nat.le_succ _) enough
  obtain ⟨center, ample⟩ :=
    tournament_has_large_outSet T tournament.1 tournament.2 _ enoughNeighbors
  obtain ⟨branches, centerArcs, respects⟩ :=
    branches_in_outNeighbors A length T tournament.1 tournament.2 center ample
  let p := addOutside branches center (fun u h => tournament.1 center (h ▸ centerArcs u))
  exact ⟨p, centerArcs, respects⟩


/-- Every subdivided oriented star, with independently directed leaf groups, has
a tournament embedding at the same budget as a pure out-star. Parallel arcs
to a common leaf have the direction of that leaf group. -/
theorem mixed_star_subdivision {O I : Type*} [Fintype O] [Fintype I]
    (outArcs : O → Type*) [∀ b, Fintype (outArcs b)]
    (inArcs : I → Type*) [∀ b, Fintype (inArcs b)]
    (outLength : (b : O) → outArcs b → ℕ)
    (inLength : (b : I) → inArcs b → ℕ)
    {N : ℕ}
    (enough : 2 * ((∑ b : O, (2 * (∑ a, outLength b a) + 1)) +
      (∑ b : I, (2 * (∑ a, inLength b a) + 1))) + 1 ≤ N)
    (T : Fin N → Fin N → Prop) (tournament : ramseyIsTournament T) :
    ∃ p : Option (Sum (Σ b, BranchVertex (outLength b)) (Σ b, BranchVertex (inLength b))) ↪ Fin N,
      (∀ u, T (p none) (p (some (Sum.inl u)))) ∧
      (∀ u, T (p (some (Sum.inr u))) (p none)) ∧
      (∀ b x y, BranchArc (outLength b) x y →
        T (p (some (Sum.inl ⟨b, x⟩))) (p (some (Sum.inl ⟨b, y⟩)))) ∧
      (∀ b x y, BranchArc (inLength b) x y →
        T (p (some (Sum.inr ⟨b, y⟩))) (p (some (Sum.inr ⟨b, x⟩)))) := by
  classical
  obtain ⟨center, outCapacity, inCapacity⟩ :=
    tournament_has_large_in_and_out_sets T tournament.1 tournament.2
      (∑ b : O, (2 * (∑ a, outLength b a) + 1))
      (∑ b : I, (2 * (∑ a, inLength b a) + 1)) (by simpa using enough)
  obtain ⟨outPlace, away, outPaths⟩ :=
    branches_in_outNeighbors outArcs outLength T tournament.1 tournament.2 center outCapacity
  obtain ⟨inPlace, toward, inPaths⟩ :=
    branches_in_outNeighbors inArcs inLength (fun a b => T b a) tournament.1
      (reversal_is_tournament T tournament.2) center inCapacity
  have separate (u v) : outPlace u ≠ inPlace v := by
    intro equal
    have goesOut := away u
    have different : center ≠ outPlace u := fun h => tournament.1 center (h.symm ▸ goesOut)
    rw [equal] at goesOut different
    exact (tournament.2 center (inPlace v) different).mp goesOut (toward v)
  let placeLeaves :
      Sum (Σ b, BranchVertex (outLength b)) (Σ b, BranchVertex (inLength b)) ↪ Fin N :=
    ⟨Sum.elim outPlace inPlace, by
      intro a b equal
      cases a with
      | inl u =>
        cases b with
        | inl v => exact congrArg Sum.inl (outPlace.injective equal)
        | inr v => exact (separate u v equal).elim
      | inr u =>
        cases b with
        | inl v => exact (separate v u equal.symm).elim
        | inr v => exact congrArg Sum.inr (inPlace.injective equal)⟩
  have outside (u) : placeLeaves u ≠ center := by
    cases u with
    | inl v => exact fun h => tournament.1 center (h ▸ away v)
    | inr v => exact fun h => tournament.1 center (h ▸ toward v)
  exact ⟨addOutside placeLeaves center outside, away, toward, outPaths, inPaths⟩

end OrientedRamsey

#print axioms OrientedRamsey.tournament_paths_to_sink
#print axioms OrientedRamsey.out_star_subdivision
#print axioms OrientedRamsey.mixed_star_subdivision

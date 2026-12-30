/-
Licensed under the Apache License, Version 2.0; see the files LICENSE and NOTICE.
-/
import Mathlib

/-!
# Continuous selections for pairs, and the spaces of Roy, Ostaszewski and Kulesza

The three spaces are the classical completely metrizable spaces that have a base of clopen sets but positive
covering dimension. Their definitions are in this file: `kulesza` (with `tailClass`), `Ostaszewski` and `Roy`
(both are special cases of `CodedSpace`).

Main statements, all in the namespace `ClassicalSpaces`:

* `main_theorem`: let `O` be a nonempty open subset of one of the three spaces and `g` a continuous injective
  map from `O` to a Hausdorff space `Z`. Then the family of the subsets of `Z` with one or two points has no
  continuous selection.
* `no_weak_selection`: the special case `Z = O`.
* `no_closed_selection`: none of the three spaces has a continuous selection for its nonempty closed subsets.
  So none of them is an example for Question 15 of V. Gutev and T. Nogura, *Selection problems for
  hyperspaces* (Open Problems in Topology II, Chapter 17).
* `exists_enumeration`, `exists_bijections`: the choices in the definitions of the spaces are possible.

That the spaces are completely metrizable and have positive covering dimension is known and is not proved here.
The written proof is in `PROOF.md`.
-/

open Set Topology TopologicalSpace Ordinal

namespace ClassicalSpaces

/-! ## Definitions -/

/-! The next four definitions are copied unchanged from google-deepmind/formal-conjectures (Apache
License 2.0), `FormalConjectures/Books/OpenProblemsInTopologyII/Chapter17.lean`. -/

def IsSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) (f : Set X → X) : Prop :=
  letI := TopologicalSpace.vietoris X
  ContinuousOn f D ∧ ∀ s ∈ D, f s ∈ s

def HasSelection {X : Type*} [TopologicalSpace X] (D : Set (Set X)) : Prop :=
  ∃ f, IsSelection D f

def finiteFamily (X : Type*) (n : ℕ) : Set (Set X) :=
  {s | s.Nonempty ∧ s.encard ≤ n}

def closedFamily (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {s | s.Nonempty ∧ IsClosed s}

/-! ### Words and sequences -/

section Words

variable {A : Type*}

/-- the word of the first `k` letters of the sequence `t` -/
def pre (t : ℕ → A) (k : ℕ) : List A := (List.range k).map t

/-- the sequence `c, t 0, t 1, …` -/
def cons (c : A) (t : ℕ → A) : ℕ → A
  | 0 => c
  | k + 1 => t k

/-- the sequence that begins with the word `s` and continues with `t` -/
def app (s : List A) (t : ℕ → A) : ℕ → A := s.foldr cons t

theorem pre_length (t : ℕ → A) (k : ℕ) : (pre t k).length = k := by simp [pre]

theorem pre_succ (t : ℕ → A) (k : ℕ) : pre t (k + 1) = pre t k ++ [t k] := by
  simp [pre, List.range_succ]

theorem pre_add (t : ℕ → A) (m k : ℕ) : pre t (m + k) = pre t m ++ pre (fun n => t (m + n)) k := by
  induction k with
  | zero => simp [pre]
  | succ k ih => rw [← add_assoc, pre_succ, ih, pre_succ, List.append_assoc]

theorem take_pre (t : ℕ → A) {m n : ℕ} (h : m ≤ n) : (pre t n).take m = pre t m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add, List.take_left' (pre_length t m)]

theorem pre_cons (c : A) (t : ℕ → A) (k : ℕ) : pre (cons c t) (k + 1) = c :: pre t k := by
  simp [pre, List.range_succ_eq_map, cons, Function.comp_def]

theorem app_nil (t : ℕ → A) : app [] t = t := rfl

theorem app_cons (c : A) (s : List A) (t : ℕ → A) : app (c :: s) t = cons c (app s t) := rfl

theorem app_append (s s' : List A) (t : ℕ → A) : app (s ++ s') t = app s (app s' t) := by
  simp [app, List.foldr_append]

theorem pre_app (s : List A) (t : ℕ → A) (k : ℕ) : pre (app s t) (s.length + k) = s ++ pre t k := by
  induction s with
  | nil => simp [app_nil]
  | cons c s ih =>
    have h : (c :: s).length + k = (s.length + k) + 1 := by simp only [List.length_cons]; ring
    rw [h, app_cons, pre_cons, ih, List.cons_append]

theorem pre_app_self (s : List A) (t : ℕ → A) : pre (app s t) s.length = s := by
  simpa [pre] using pre_app s t 0

/-- a regulator: a countable set of forbidden letters for every pair of words -/
def Regulator (F : List A → List A → Set A) : Prop := ∀ u v, (F u v).Countable

/-- the sequences `t` and `t'` avoid the letters that are forbidden by `F` -/
def Follows (F : List A → List A → Set A) (t t' : ℕ → A) : Prop :=
  ∀ k, t k ∉ F (pre t k) (pre t' k) ∧ t' k ∉ F (pre t k) (pre t' k)

/-- a set of pairs of letters that has a member outside every countable set of letters -/
def Large (P : Set (A × A)) : Prop :=
  ∀ C : Set A, C.Countable → ∃ c e, (c, e) ∈ P ∧ c ∉ C ∧ e ∉ C

/-- The limit property. `pt x` is the point given by the sequence `x`, and `W s` is the cylinder of the word `s`. -/
def LimitProperty {Y : Type*} [TopologicalSpace Y] (pt : (ℕ → A) → Y) (W : List A → Set Y) : Prop :=
  ∀ s s' : List A, s ≠ [] → s.length = s'.length → ∀ P Q : Set (A × A), Large P → Large Q →
    ∀ F : A → A → List A → List A → Set A, (∀ c e, Regulator (F c e)) →
      ∃ p ∈ W s, ∃ q ∈ W s', p ≠ q ∧
        (∀ U ∈ 𝓝 p, ∀ V ∈ 𝓝 q, ∃ c e t t', (c, e) ∈ P ∧ Follows (F c e) t t' ∧
          pt (app s (cons c t)) ∈ U ∧ pt (app s' (cons e t')) ∈ V) ∧
        (∀ U ∈ 𝓝 p, ∀ V ∈ 𝓝 q, ∃ c e t t', (c, e) ∈ Q ∧ Follows (F c e) t t' ∧
          pt (app s (cons c t)) ∈ U ∧ pt (app s' (cons e t')) ∈ V)

end Words

/-! ### The common form of the spaces of Roy and Ostaszewski -/

/-- The points: infinite sequences of signed letters, and triples of a finite word of signed letters, a parameter
and an infinite sequence of unsigned letters. -/
inductive CodedSpace {B I : Type*} (a L : I → ℕ → B) : Type _
  | first (x : ℕ → B × Bool) : CodedSpace a L
  | second (t : List (B × Bool)) (i : I) (z : ℕ → B) : CodedSpace a L

namespace CodedSpace

variable {B I : Type*} {a L : I → ℕ → B}

/-- the points that begin with the word `t` -/
def W (t : List (B × Bool)) : Set (CodedSpace a L) :=
  {p | match p with
    | first x => pre x t.length = t
    | second t' _ _ => t <+: t'}

/-- the word `(a i j, σ), (L i j, -σ), (z 0, -σ), …, (z (h-1), -σ)` -/
def code (a L : I → ℕ → B) (i : I) (z : ℕ → B) (h j : ℕ) (σ : Bool) : List (B × Bool) :=
  (a i j, σ) :: (L i j, !σ) :: (pre z h).map (fun b => (b, !σ))

/-- the basic neighbourhoods of the points of the second kind -/
def N (h : ℕ) (t : List (B × Bool)) (i : I) (z : ℕ → B) : Set (CodedSpace a L) :=
  {p | (∃ u, p = second t i u ∧ ∀ k < h, u k = z k) ∨ ∃ j ≥ h, ∃ σ, p ∈ W (t ++ code a L i z h j σ)}

theorem first_mem_W {x : ℕ → B × Bool} {t : List (B × Bool)} :
    (first x : CodedSpace a L) ∈ W t ↔ pre x t.length = t := Iff.rfl

theorem second_mem_W {t' t : List (B × Bool)} {i : I} {z : ℕ → B} :
    (second t' i z : CodedSpace a L) ∈ W t ↔ t <+: t' := Iff.rfl

theorem W_append (s s' : List (B × Bool)) : (W (s ++ s') : Set (CodedSpace a L)) ⊆ W s := by
  rintro (x | ⟨t, i, z⟩) h
  · rw [first_mem_W] at h ⊢
    have h1 := congrArg (List.take s.length) h
    rwa [take_pre _ (by simp), List.take_left'] at h1
  · rw [second_mem_W] at h ⊢
    exact (List.prefix_append s s').trans h

theorem W_pre_anti (x : ℕ → B × Bool) {m n : ℕ} (h : m ≤ n) :
    (W (pre x n) : Set (CodedSpace a L)) ⊆ W (pre x m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pre_add]
  exact W_append _ _

theorem N_anti {t : List (B × Bool)} {i : I} {z : ℕ → B} {m n : ℕ} (h : m ≤ n) :
    (N n t i z : Set (CodedSpace a L)) ⊆ N m t i z := by
  rintro p (⟨u, rfl, hu⟩ | ⟨j, hj, σ, hp⟩)
  · exact Or.inl ⟨u, rfl, fun k hk => hu k (hk.trans_le h)⟩
  · refine Or.inr ⟨j, h.trans hj, σ, ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : t ++ code a L i z (m + k) j σ =
        (t ++ code a L i z m j σ) ++ (pre (fun n => z (m + n)) k).map (fun b => (b, !σ)) := by
      simp [code, pre_add]
    rw [h1] at hp
    exact W_append _ _ hp

/-- A set is open if it contains with every point a basic neighbourhood of the point. -/
instance : TopologicalSpace (CodedSpace a L) where
  IsOpen U := (∀ x, first x ∈ U → ∃ n, W (pre x n) ⊆ U) ∧ ∀ t i z, second t i z ∈ U → ∃ h, N h t i z ⊆ U
  isOpen_univ := ⟨fun _ _ => ⟨0, subset_univ _⟩, fun _ _ _ _ => ⟨0, subset_univ _⟩⟩
  isOpen_inter := by
    rintro U V ⟨h1, h2⟩ ⟨h3, h4⟩
    refine ⟨fun x hx => ?_, fun t i z hx => ?_⟩
    · obtain ⟨m, hm⟩ := h1 x hx.1
      obtain ⟨n, hn⟩ := h3 x hx.2
      exact ⟨max m n, subset_inter ((W_pre_anti x (le_max_left m n)).trans hm)
        ((W_pre_anti x (le_max_right m n)).trans hn)⟩
    · obtain ⟨m, hm⟩ := h2 t i z hx.1
      obtain ⟨n, hn⟩ := h4 t i z hx.2
      exact ⟨max m n, subset_inter ((N_anti (le_max_left m n)).trans hm) ((N_anti (le_max_right m n)).trans hn)⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨fun x hx => ?_, fun t i z hx => ?_⟩
    · obtain ⟨U, hU, hx⟩ := hx
      obtain ⟨n, hn⟩ := (hS U hU).1 x hx
      exact ⟨n, hn.trans (subset_sUnion_of_mem hU)⟩
    · obtain ⟨U, hU, hx⟩ := hx
      obtain ⟨n, hn⟩ := (hS U hU).2 t i z hx
      exact ⟨n, hn.trans (subset_sUnion_of_mem hU)⟩

theorem isOpen_def {U : Set (CodedSpace a L)} : IsOpen U ↔
    (∀ x, first x ∈ U → ∃ n, W (pre x n) ⊆ U) ∧ ∀ t i z, second t i z ∈ U → ∃ h, N h t i z ⊆ U := Iff.rfl

end CodedSpace

/-- the countable ordinals -/
abbrev Omega1 : Type 1 := Set.Iio (ω₁ : Ordinal.{0})

/-- Ostaszewski's space for a choice of enumerations of the infinite countable ordinals. -/
abbrev Ostaszewski (e : {α : Omega1 // ω ≤ (α : Ordinal)} → ℕ → Omega1) : Type 1 :=
  CodedSpace e (fun α _ => (α : Omega1))

/-- the positive real numbers -/
abbrev PosReal : Type := Set.Ioi (0 : ℝ)

/-- the sequences of different positive real numbers -/
abbrev InjSeq : Type := {y : ℕ → PosReal // Function.Injective y}

/-- Roy's space for a choice of bijections from the positive real numbers to the sequences in which `r` occurs. -/
abbrev Roy (J : ∀ r : PosReal, PosReal ≃ {y : InjSeq // r ∈ range y.1}) : Type :=
  CodedSpace (fun (y : InjSeq) j => y.1 j) (fun y j => (J (y.1 j)).symm ⟨y, j, rfl⟩)

/-- the class of the letters that may follow `α, α + k` in Kulesza's space -/
def tailClass (k : ℕ) : Set Ordinal.{0} :=
  {β | (∃ α, Order.IsSuccLimit α ∧ β = α + k) ∨ (k = 1 ∧ β < ω)}

/-- Kulesza's space, a subspace of the product of countably many copies of the space of countable ordinals -/
def kulesza : Set (ℕ → Ordinal.{0}) :=
  {x | (∀ n, x n < ω₁) ∧ ((∀ n, ¬ Order.IsSuccLimit (x n)) ∨
    ∃ k, 1 ≤ k ∧ (∀ n < k, ¬ Order.IsSuccLimit (x n)) ∧ Order.IsSuccLimit (x k) ∧ x (k + 1) = x k + k ∧
      ∀ n, k + 2 ≤ n → x n ∈ tailClass k)}

/-! ## The core of the proof -/

section Core

variable {A : Type*}

theorem cons_eta (t : ℕ → A) : cons (t 0) (fun k => t (k + 1)) = t := by
  funext k
  cases k <;> rfl

theorem pre_succ' (t : ℕ → A) (k : ℕ) : pre t (k + 1) = t 0 :: pre (fun n => t (n + 1)) k := by
  conv_lhs => rw [← cons_eta t]
  exact pre_cons _ _ _

theorem app_eq_app {s s' : List A} {t t' : ℕ → A} (hl : s.length = s'.length) (h : app s t = app s' t') :
    s = s' := by
  have h1 := pre_app_self s t
  have h2 := pre_app_self s' t'
  rw [h, hl, h2] at h1
  exact h1.symm

theorem eq_of_pre_eq {x y : ℕ → A} (h : ∀ n, pre x n = pre y n) : x = y := by
  funext k
  have h1 := h (k + 1)
  rw [pre_succ, pre_succ, h k] at h1
  simpa using h1

/-- choosing two sequences letter by letter -/
theorem exists_seq (J : List A → List A → A → A → Prop) (h : ∀ u v, ∃ c e, J u v c e) :
    ∃ z x : ℕ → A, ∀ n, J (pre z n) (pre x n) (z n) (x n) := by
  choose c e hJ using h
  let st : ℕ → List A × List A := fun n =>
    Nat.rec (([], []) : List A × List A) (fun _ p => (p.1 ++ [c p.1 p.2], p.2 ++ [e p.1 p.2])) n
  have hst : ∀ n, st (n + 1) = ((st n).1 ++ [c (st n).1 (st n).2], (st n).2 ++ [e (st n).1 (st n).2]) :=
    fun n => rfl
  let z : ℕ → A := fun n => c (st n).1 (st n).2
  let x : ℕ → A := fun n => e (st n).1 (st n).2
  have h1 : ∀ n, pre z n = (st n).1 ∧ pre x n = (st n).2 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [pre_succ, pre_succ, ih.1, ih.2, hst]
      exact ⟨rfl, rfl⟩
  refine ⟨z, x, fun n => ?_⟩
  rw [(h1 n).1, (h1 n).2]
  exact hJ _ _

theorem Follows.mono {F G : List A → List A → Set A} {t t' : ℕ → A} (h : Follows G t t')
    (hFG : ∀ u v, F u v ⊆ G u v) : Follows F t t' :=
  fun k => ⟨fun h1 => (h k).1 (hFG _ _ h1), fun h1 => (h k).2 (hFG _ _ h1)⟩

/-- `Typ r s s'`: typically `r` holds between a point that begins with `s` and one that begins with `s'` -/
def Typ (r : (ℕ → A) → (ℕ → A) → Prop) (s s' : List A) : Prop :=
  ∃ F : List A → List A → Set A, Regulator F ∧ ∀ t t', Follows F t t' → r (app s t) (app s' t')

theorem Typ.swap {r : (ℕ → A) → (ℕ → A) → Prop} {s s' : List A} (h : Typ r s s') :
    Typ (fun x y => r y x) s' s := by
  obtain ⟨F, h1, h2⟩ := h
  exact ⟨fun u v => F v u, fun u v => h1 v u, fun t t' ht => h2 t' t fun k => ⟨(ht k).2, (ht k).1⟩⟩

/-- If `r` typically holds for almost all extensions by one letter, then it holds typically. -/
theorem Typ.of_extensions {r : (ℕ → A) → (ℕ → A) → Prop} {s s' : List A} {C : Set A} (hC : C.Countable)
    (h : ∀ c e, c ∉ C → e ∉ C → Typ r (s ++ [c]) (s' ++ [e])) : Typ r s s' := by
  classical
  have h1 : ∀ c e, ∃ F : List A → List A → Set A, Regulator F ∧ (c ∉ C → e ∉ C →
      ∀ t t', Follows F t t' → r (app (s ++ [c]) t) (app (s' ++ [e]) t')) := by
    intro c e
    by_cases hc : c ∉ C ∧ e ∉ C
    · obtain ⟨F, h2, h3⟩ := h c e hc.1 hc.2
      exact ⟨F, h2, fun _ _ => h3⟩
    · exact ⟨fun _ _ => ∅, fun _ _ => countable_empty, fun h2 h3 => absurd ⟨h2, h3⟩ hc⟩
  choose F hF1 hF2 using h1
  refine ⟨fun u v => match u, v with
    | c :: u, e :: v => F c e u v
    | _, _ => C, ?_, ?_⟩
  · intro u v
    match u, v with
    | c :: u, e :: v => exact hF1 c e u v
    | [], _ => exact hC
    | _ :: _, [] => exact hC
  · intro t t' ht
    have h0 := ht 0
    have h2 := hF2 (t 0) (t' 0) h0.1 h0.2 (fun k => t (k + 1)) (fun k => t' (k + 1)) (by
      intro k
      have h3 := ht (k + 1)
      rw [pre_succ' t, pre_succ' t'] at h3
      exact h3)
    rw [app_append, app_append] at h2
    have h4 : app [t 0] (fun k => t (k + 1)) = t := cons_eta t
    have h5 : app [t' 0] (fun k => t' (k + 1)) = t' := cons_eta t'
    rwa [h4, h5] at h2

variable {Y : Type*} [TopologicalSpace Y]

/-- Two typical sets of pairs cannot both be large. -/
theorem not_large {pt : (ℕ → A) → Y} {W : List A → Set Y} (hL : LimitProperty pt W)
    (hinj : Function.Injective pt) {O : Set Y} {w : Y → Y → Prop}
    (hw1 : ∀ p ∈ O, ∀ q ∈ O, p ≠ q → (w p q ↔ ¬ w q p))
    (hw2 : ∀ p ∈ O, ∀ q ∈ O, p ≠ q → w p q → ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∀ p' ∈ U, ∀ q' ∈ V, w p' q')
    {s s' : List A} (hs : s ≠ []) (hl : s.length = s'.length) (hsO : W s ⊆ O) (hsO' : W s' ⊆ O)
    (hpt : ∀ u : List A, ∀ t, pt (app u t) ∈ W u) (hW : ∀ u v : List A, W (u ++ v) ⊆ W u) :
    ¬ (Large {p : A × A | s ++ [p.1] ≠ s' ++ [p.2] ∧ Typ (fun x y => w (pt x) (pt y)) (s ++ [p.1]) (s' ++ [p.2])} ∧
      Large {p : A × A | s ++ [p.1] ≠ s' ++ [p.2] ∧ Typ (fun x y => w (pt y) (pt x)) (s ++ [p.1]) (s' ++ [p.2])}) := by
  classical
  rintro ⟨hP, hQ⟩
  have h1 : ∀ c e, ∃ F : List A → List A → Set A, Regulator F ∧
      (Typ (fun x y => w (pt x) (pt y)) (s ++ [c]) (s' ++ [e]) →
        ∀ t t', Follows F t t' → w (pt (app (s ++ [c]) t)) (pt (app (s' ++ [e]) t'))) ∧
      (Typ (fun x y => w (pt y) (pt x)) (s ++ [c]) (s' ++ [e]) →
        ∀ t t', Follows F t t' → w (pt (app (s' ++ [e]) t')) (pt (app (s ++ [c]) t))) := by
    intro c e
    by_cases h2 : Typ (fun x y => w (pt x) (pt y)) (s ++ [c]) (s' ++ [e]) <;>
    by_cases h3 : Typ (fun x y => w (pt y) (pt x)) (s ++ [c]) (s' ++ [e])
    · obtain ⟨F, hF, hF'⟩ := h2
      obtain ⟨G, hG, hG'⟩ := h3
      exact ⟨fun u v => F u v ∪ G u v, fun u v => (hF u v).union (hG u v),
        fun _ t t' ht => hF' t t' (ht.mono fun _ _ => subset_union_left),
        fun _ t t' ht => hG' t t' (ht.mono fun _ _ => subset_union_right)⟩
    · obtain ⟨F, hF, hF'⟩ := h2
      exact ⟨F, hF, fun _ => hF', fun h => absurd h h3⟩
    · obtain ⟨G, hG, hG'⟩ := h3
      exact ⟨G, hG, fun h => absurd h h2, fun _ => hG'⟩
    · exact ⟨fun _ _ => ∅, fun _ _ => countable_empty, fun h => absurd h h2, fun h => absurd h h3⟩
  choose F hF1 hF2 hF3 using h1
  obtain ⟨p, hp, q, hq, hpq, h4, h5⟩ := hL s s' hs hl _ _ hP hQ F hF1
  have hO : ∀ c e t t', s ++ [c] ≠ s' ++ [e] → pt (app (s ++ [c]) t) ∈ O ∧ pt (app (s' ++ [e]) t') ∈ O ∧
      pt (app (s ++ [c]) t) ≠ pt (app (s' ++ [e]) t') := by
    intro c e t t' hne
    refine ⟨hsO (hW _ _ (hpt _ _)), hsO' (hW _ _ (hpt _ _)), fun h => hne ?_⟩
    exact app_eq_app (by simp [hl]) (hinj h)
  have hc : ∀ (u : List A) (c : A) t, app u (cons c t) = app (u ++ [c]) t := by
    intro u c t
    rw [app_append]
    rfl
  by_cases hw : w p q
  · obtain ⟨U, hU, V, hV, h6⟩ := hw2 p (hsO hp) q (hsO' hq) hpq hw
    obtain ⟨c, e, t, t', ⟨hne, hce⟩, hf, h7, h8⟩ := h5 U hU V hV
    rw [hc] at h7 h8
    obtain ⟨h9, h10, h11⟩ := hO c e t t' hne
    exact (hw1 _ h9 _ h10 h11).1 (h6 _ h7 _ h8) (hF3 c e hce t t' hf)
  · have hw' : w q p := (hw1 q (hsO' hq) p (hsO hp) hpq.symm).2 hw
    obtain ⟨V, hV, U, hU, h6⟩ := hw2 q (hsO' hq) p (hsO hp) hpq.symm hw'
    obtain ⟨c, e, t, t', ⟨hne, hce⟩, hf, h7, h8⟩ := h4 U hU V hV
    rw [hc] at h7 h8
    obtain ⟨h9, h10, h11⟩ := hO c e t t' hne
    exact (hw1 _ h9 _ h10 h11).1 (hF2 c e hce t t' hf) (h6 _ h8 _ h7)

/-- The core of the proof: no relation behaves like a continuous weak selection on `O`. -/
theorem core [Uncountable A] {pt : (ℕ → A) → Y} {W : List A → Set Y} (hL : LimitProperty pt W)
    (hinj : Function.Injective pt) (hpt : ∀ u : List A, ∀ t, pt (app u t) ∈ W u)
    (hW : ∀ u v : List A, W (u ++ v) ⊆ W u) (hN : ∀ x, ∀ U ∈ 𝓝 (pt x), ∃ n, W (pre x n) ⊆ U)
    {O : Set Y} {w : Y → Y → Prop}
    (hw1 : ∀ p ∈ O, ∀ q ∈ O, p ≠ q → (w p q ↔ ¬ w q p))
    (hw2 : ∀ p ∈ O, ∀ q ∈ O, p ≠ q → w p q → ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∀ p' ∈ U, ∀ q' ∈ V, w p' q')
    {s : List A} (hs : s ≠ []) (hsO : W s ⊆ O) : False := by
  classical
  have hun : ∀ C : Set A, C.Countable → ∃ c, c ∉ C := by
    intro C hC
    by_contra h
    push Not at h
    exact not_countable (α := A) (countable_univ_iff.1 (hC.mono fun x _ => h x))
  -- a pair of words without typical winner
  let Irr : List A → List A → Prop := fun u v => ¬ Typ (fun x y => w (pt x) (pt y)) u v ∧
    ¬ Typ (fun x y => w (pt y) (pt x)) u v
  -- extensions
  have step : ∀ u v : List A, u ≠ [] → u.length = v.length → W u ⊆ O → W v ⊆ O → u ≠ v → Irr u v →
      ∃ c e, Irr (u ++ [c]) (v ++ [e]) := by
    intro u v hu hl huO hvO hne hirr
    by_contra hcon
    push Not at hcon
    have hne' : ∀ c e, u ++ [c] ≠ v ++ [e] := fun c e h => hne (List.append_inj_left h hl)
    have h1 : ∀ c e, Typ (fun x y => w (pt x) (pt y)) (u ++ [c]) (v ++ [e]) ∨
        Typ (fun x y => w (pt y) (pt x)) (u ++ [c]) (v ++ [e]) := by
      intro c e
      by_contra h2
      push Not at h2
      exact hcon c e h2
    have h3 := not_large hL hinj hw1 hw2 hu hl huO hvO hpt hW
    rw [not_and_or] at h3
    rcases h3 with h3 | h3
    · unfold Large at h3
      push Not at h3
      obtain ⟨C, hC, h4⟩ := h3
      refine hirr.2 (Typ.of_extensions hC fun c e hc he => ?_)
      rcases h1 c e with h5 | h5
      · exact absurd (h4 c e ⟨hne' c e, h5⟩ hc) he
      · exact h5
    · unfold Large at h3
      push Not at h3
      obtain ⟨C, hC, h4⟩ := h3
      refine hirr.1 (Typ.of_extensions hC fun c e hc he => ?_)
      rcases h1 c e with h5 | h5
      · exact h5
      · exact absurd (h4 c e ⟨hne' c e, h5⟩ hc) he
  -- the first pair
  have start : ∃ c e, c ≠ e ∧ Irr (s ++ [c]) (s ++ [e]) := by
    by_contra hcon
    push Not at hcon
    have hne' : ∀ c e, c ≠ e → s ++ [c] ≠ s ++ [e] := fun c e h h' => h (by simpa using h')
    have h1 : ∀ c e, c ≠ e → Typ (fun x y => w (pt x) (pt y)) (s ++ [c]) (s ++ [e]) ∨
        Typ (fun x y => w (pt y) (pt x)) (s ++ [c]) (s ++ [e]) := by
      intro c e hce
      by_contra h2
      push Not at h2
      exact hcon c e hce h2
    have h3 := not_large hL hinj hw1 hw2 hs rfl hsO hsO hpt hW
    rw [not_and_or] at h3
    rcases h3 with h3 | h3
    · unfold Large at h3
      push Not at h3
      obtain ⟨C, hC, h4⟩ := h3
      obtain ⟨c, hc⟩ := hun C hC
      obtain ⟨e, he⟩ := hun (insert c C) (hC.insert c)
      have hce : c ≠ e := fun h => he (h ▸ mem_insert _ _)
      have he' : e ∉ C := fun h => he (mem_insert_of_mem _ h)
      rcases h1 c e hce with h5 | h5
      · exact he' (h4 c e ⟨hne' c e hce, h5⟩ hc)
      · exact hc (h4 e c ⟨hne' e c hce.symm, h5.swap⟩ he')
    · unfold Large at h3
      push Not at h3
      obtain ⟨C, hC, h4⟩ := h3
      obtain ⟨c, hc⟩ := hun C hC
      obtain ⟨e, he⟩ := hun (insert c C) (hC.insert c)
      have hce : c ≠ e := fun h => he (h ▸ mem_insert _ _)
      have he' : e ∉ C := fun h => he (mem_insert_of_mem _ h)
      rcases h1 c e hce with h5 | h5
      · exact hc (h4 e c ⟨hne' e c hce.symm, h5.swap⟩ he')
      · exact he' (h4 c e ⟨hne' c e hce, h5⟩ hc)
  -- the two sequences
  obtain ⟨c₀, e₀, hce, h0⟩ := start
  let K : List A → List A → Prop := fun u v => u.length = v.length ∧
    Irr (s ++ [c₀] ++ u) (s ++ [e₀] ++ v)
  obtain ⟨z, x, hzx⟩ := exists_seq (fun u v c e => K u v → K (u ++ [c]) (v ++ [e])) (by
    intro u v
    by_cases hK : K u v
    · obtain ⟨c, e, h1⟩ := step (s ++ [c₀] ++ u) (s ++ [e₀] ++ v) (by simp) (by simp [hK.1])
        (by rw [List.append_assoc]; exact (hW _ _).trans hsO) (by rw [List.append_assoc]; exact (hW _ _).trans hsO)
        (by
          intro h
          have h2 := List.append_inj_left h (by simp)
          exact hce (by simpa using h2)) hK.2
      refine ⟨c, e, fun _ => ⟨by simp [hK.1], ?_⟩⟩
      rw [← List.append_assoc, ← List.append_assoc]
      exact h1
    · obtain ⟨c, -⟩ := hun ∅ countable_empty
      exact ⟨c, c, fun h => absurd h hK⟩)
  have hK : ∀ n, K (pre z n) (pre x n) := by
    intro n
    induction n with
    | zero => exact ⟨rfl, by simpa [pre] using h0⟩
    | succ n ih =>
      rw [pre_succ, pre_succ]
      exact hzx n ih
  -- the two points
  set z' : ℕ → A := app (s ++ [c₀]) z with hz'
  set x' : ℕ → A := app (s ++ [e₀]) x with hx'
  have hne : pt z' ≠ pt x' := by
    intro h
    have h1 := app_eq_app (by simp) (hinj h)
    exact hce (by simpa using h1)
  have hzO : pt z' ∈ O := hsO (hW _ _ (hpt _ _))
  have hxO : pt x' ∈ O := hsO (hW _ _ (hpt _ _))
  have hpre : ∀ (c : A) (y : ℕ → A) (m : ℕ), pre (app (s ++ [c]) y) ((s ++ [c]).length + m) = s ++ [c] ++ pre y m :=
    fun c y m => pre_app _ _ _
  have hanti : ∀ (y : ℕ → A) (m k : ℕ), W (pre y (m + k)) ⊆ W (pre y m) := by
    intro y m k
    rw [pre_add]
    exact hW _ _
  have final : ∀ U ∈ 𝓝 (pt z'), ∀ V ∈ 𝓝 (pt x'), ∃ m, W (s ++ [c₀] ++ pre z m) ⊆ U ∧ W (s ++ [e₀] ++ pre x m) ⊆ V := by
    intro U hU V hV
    obtain ⟨m, hm⟩ := hN z' U hU
    obtain ⟨k, hk⟩ := hN x' V hV
    refine ⟨m + k, ?_, ?_⟩
    · rw [← hpre, show (s ++ [c₀]).length + (m + k) = m + ((s ++ [c₀]).length + k) by ring]
      exact (hanti _ _ _).trans hm
    · rw [← hpre, show (s ++ [e₀]).length + (m + k) = k + ((s ++ [e₀]).length + m) by ring]
      exact (hanti _ _ _).trans hk
  by_cases hw : w (pt z') (pt x')
  · obtain ⟨U, hU, V, hV, h6⟩ := hw2 _ hzO _ hxO hne hw
    obtain ⟨m, h7, h8⟩ := final U hU V hV
    exact (hK m).2.1 ⟨fun _ _ => ∅, fun _ _ => countable_empty, fun t t' _ =>
      h6 _ (h7 (hpt _ _)) _ (h8 (hpt _ _))⟩
  · have hw' : w (pt x') (pt z') := (hw1 _ hxO _ hzO hne.symm).2 hw
    obtain ⟨V, hV, U, hU, h6⟩ := hw2 _ hxO _ hzO hne.symm hw'
    obtain ⟨m, h7, h8⟩ := final U hU V hV
    exact (hK m).2.2 ⟨fun _ _ => ∅, fun _ _ => countable_empty, fun t t' _ =>
      h6 _ (h8 (hpt _ _)) _ (h7 (hpt _ _))⟩

end Core

/-! ## Coded spaces: open sets and the Hausdorff property -/

namespace CodedSpace

/-! ### Lemmas about words -/

theorem pre_congr {A : Type*} {u z : ℕ → A} {h : ℕ} (H : ∀ k < h, u k = z k) :
    pre u h = pre z h := by
  induction h with
  | zero => simp [pre]
  | succ h ih =>
    have h1 : pre u h = pre z h := ih (fun k hk => H k (by omega))
    have h2 : u h = z h := H h (by omega)
    rw [pre_succ, pre_succ, h1, h2]

theorem pre_last {A : Type*} {x y : ℕ → A} {k : ℕ} (h : pre x (k + 1) = pre y (k + 1)) :
    x k = y k := by
  rw [pre_succ, pre_succ] at h
  have h1 : (pre x k).length = (pre y k).length := by rw [pre_length, pre_length]
  have h2 : [x k] = [y k] := (List.append_inj h h1).2
  exact (List.cons.inj h2).1

theorem pre_pfx {A : Type*} (x : ℕ → A) {m n : ℕ} (h : m ≤ n) : pre x m <+: pre x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨pre (fun n => x (m + n)) k, (pre_add x m k).symm⟩

theorem pfx_refl {A : Type*} (t : List A) : t <+: t := ⟨[], List.append_nil t⟩

theorem pfx_length {A : Type*} {s s' : List A} (h : s <+: s') : s.length ≤ s'.length := by
  obtain ⟨r, rfl⟩ := h
  rw [List.length_append]
  exact Nat.le_add_right _ _

theorem pfx_eq {A : Type*} {s s' : List A} (h : s <+: s') (hl : s'.length ≤ s.length) :
    s = s' := by
  obtain ⟨r, rfl⟩ := h
  cases r with
  | nil => exact (List.append_nil s).symm
  | cons b r =>
    exfalso
    rw [List.length_append, List.length_cons] at hl
    omega

theorem map_fst_sign {B : Type*} (l : List B) (τ : Bool) :
    (l.map (fun b => (b, τ))).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons c l ih =>
    have h := congrArg (List.cons c) ih
    exact h

variable {B I : Type*} {a L : I → ℕ → B}

/-! ### Lemmas about `code` -/

theorem code_length (i : I) (z : ℕ → B) (h j : ℕ) (σ : Bool) :
    (code a L i z h j σ).length = h + 2 := by
  have h1 : ((pre z h).map (fun b => (b, !σ))).length = h := by
    rw [List.length_map, pre_length]
  have h2 : (code a L i z h j σ).length =
      ((pre z h).map (fun b => (b, !σ))).length + 1 + 1 := rfl
  omega

theorem code_congr {u z : ℕ → B} {h : ℕ} (H : ∀ k < h, u k = z k) (i : I) (j : ℕ) (σ : Bool) :
    code a L i u h j σ = code a L i z h j σ := by
  unfold code
  rw [pre_congr H]

theorem code_inj {i i' : I} {z z' : ℕ → B} {h j j' : ℕ} {σ σ' : Bool}
    (H : code a L i z h j σ = code a L i' z' h j' σ') :
    a i j = a i' j' ∧ L i j = L i' j' ∧ pre z h = pre z' h := by
  unfold code at H
  have h1 := List.cons.inj H
  have h2 := List.cons.inj h1.2
  refine ⟨?_, ?_, ?_⟩
  · have h3 := congrArg Prod.fst h1.1
    exact h3
  · have h3 := congrArg Prod.fst h2.1
    exact h3
  · have h3 := congrArg (List.map Prod.fst) h2.2
    exact (map_fst_sign (pre z h) (!σ)).symm.trans
      (h3.trans (map_fst_sign (pre z' h) (!σ')))

theorem length_lt_code (t : List (B × Bool)) (i : I) (z : ℕ → B) (h j : ℕ) (σ : Bool) :
    t.length < (t ++ code a L i z h j σ).length := by
  have h1 : (t ++ code a L i z h j σ).length = t.length + (code a L i z h j σ).length :=
    List.length_append
  have h2 : (code a L i z h j σ).length = h + 2 := code_length i z h j σ
  omega

/-! ### Membership in the basic sets -/

theorem N_subset_W (h : ℕ) (t : List (B × Bool)) (i : I) (z : ℕ → B) :
    (N h t i z : Set (CodedSpace a L)) ⊆ W t := by
  rintro p (⟨u, rfl, _⟩ | ⟨j, _, σ, hp⟩)
  · exact second_mem_W.2 (pfx_refl t)
  · exact W_append _ _ hp

theorem mem_N_self (h : ℕ) (t : List (B × Bool)) (i : I) (z : ℕ → B) :
    (second t i z : CodedSpace a L) ∈ N h t i z :=
  Or.inl ⟨z, rfl, fun _ _ => rfl⟩

theorem first_mem_pre (x : ℕ → B × Bool) (n : ℕ) :
    (first x : CodedSpace a L) ∈ W (pre x n) :=
  first_mem_W.2 (by rw [pre_length])

theorem second_not_mem {t v : List (B × Bool)} {i : I} {u : ℕ → B} (hv : t.length < v.length) :
    ¬ ((second t i u : CodedSpace a L) ∈ W v) := by
  intro h
  have h1 : v.length ≤ t.length := pfx_length (second_mem_W.1 h)
  omega

theorem W_head {t : List (B × Bool)} {c : B × Bool} {r : List (B × Bool)} {p : CodedSpace a L}
    (h : p ∈ W (t ++ c :: r)) : p ∈ W (t ++ [c]) := by
  have h1 : t ++ c :: r = (t ++ [c]) ++ r := (List.append_assoc t [c] r).symm
  rw [h1] at h
  exact W_append _ _ h

/-! ### The basic sets are open -/

theorem isOpen_W (t : List (B × Bool)) : IsOpen (W t : Set (CodedSpace a L)) := by
  refine isOpen_def.2 ⟨fun x hx => ⟨t.length, ?_⟩, fun t' i z hx => ⟨0, ?_⟩⟩
  · have hx' : pre x t.length = t := first_mem_W.1 hx
    intro p hp
    rw [hx'] at hp
    exact hp
  · have hx' : t <+: t' := second_mem_W.1 hx
    obtain ⟨s, rfl⟩ := hx'
    intro p hp
    exact W_append t s (N_subset_W 0 (t ++ s) i z hp)

theorem isOpen_N (h : ℕ) (t : List (B × Bool)) (i : I) (z : ℕ → B) :
    IsOpen (N h t i z : Set (CodedSpace a L)) := by
  refine isOpen_def.2 ⟨fun x hx => ?_, fun t' i' u hx => ?_⟩
  · rcases hx with ⟨u, hu, _⟩ | ⟨j, hj, σ, hp⟩
    · cases hu
    · have hO : IsOpen (W (t ++ code a L i z h j σ) : Set (CodedSpace a L)) := isOpen_W _
      obtain ⟨n, hn⟩ := (isOpen_def.1 hO).1 x hp
      refine ⟨n, ?_⟩
      intro p hp'
      exact Or.inr ⟨j, hj, σ, hn hp'⟩
  · rcases hx with ⟨v, hv, hz⟩ | ⟨j, hj, σ, hp⟩
    · cases hv
      refine ⟨h, ?_⟩
      intro p hp
      rcases hp with ⟨w, hw, hwu⟩ | ⟨j, hj, σ, hp⟩
      · exact Or.inl ⟨w, hw, fun k hk => (hwu k hk).trans (hz k hk)⟩
      · rw [code_congr hz] at hp
        exact Or.inr ⟨j, hj, σ, hp⟩
    · have hO : IsOpen (W (t ++ code a L i z h j σ) : Set (CodedSpace a L)) := isOpen_W _
      obtain ⟨n, hn⟩ := (isOpen_def.1 hO).2 t' i' u hp
      refine ⟨n, ?_⟩
      intro p hp'
      exact Or.inr ⟨j, hj, σ, hn hp'⟩

/-- every nonempty open set contains a point of the first kind -/
theorem exists_first_mem [Nonempty B] {O : Set (CodedSpace a L)} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ x, (first x : CodedSpace a L) ∈ O := by
  obtain ⟨p, hp⟩ := hne
  rcases p with (x | ⟨t, i, z⟩)
  · exact ⟨x, hp⟩
  · obtain ⟨h, hh⟩ := (isOpen_def.1 hO).2 t i z hp
    have h1 : (first (app (t ++ code a L i z h h true)
        (fun _ => (Classical.arbitrary B, true))) : CodedSpace a L) ∈ N h t i z :=
      Or.inr ⟨h, le_refl h, true, first_mem_W.2 (pre_app_self _ _)⟩
    exact ⟨_, hh h1⟩

/-! ### Intersections of the basic sets -/

theorem prefix_or_prefix {s s' : List (B × Bool)} {p : CodedSpace a L}
    (h : p ∈ W s) (h' : p ∈ W s') : s <+: s' ∨ s' <+: s := by
  rcases p with (x | ⟨t, i, z⟩)
  · have hs : pre x s.length = s := first_mem_W.1 h
    have hs' : pre x s'.length = s' := first_mem_W.1 h'
    rcases le_total s.length s'.length with hl | hl
    · have h1 : pre x s.length <+: pre x s'.length := pre_pfx x hl
      rw [hs, hs'] at h1
      exact Or.inl h1
    · have h1 : pre x s'.length <+: pre x s.length := pre_pfx x hl
      rw [hs, hs'] at h1
      exact Or.inr h1
  · have hs : s <+: t := second_mem_W.1 h
    have hs' : s' <+: t := second_mem_W.1 h'
    rcases le_total s.length s'.length with hl | hl
    · exact Or.inl (List.prefix_of_prefix_length_le hs hs' hl)
    · exact Or.inr (List.prefix_of_prefix_length_le hs' hs hl)

theorem eq_of_mem {s s' : List (B × Bool)} {p : CodedSpace a L}
    (h : p ∈ W s) (h' : p ∈ W s') (hl : s.length = s'.length) : s = s' := by
  rcases prefix_or_prefix h h' with h1 | h1
  · exact pfx_eq h1 (le_of_eq hl.symm)
  · exact (pfx_eq h1 (le_of_eq hl)).symm

theorem code_head {t r : List (B × Bool)} {b : B × Bool} {i : I} {z : ℕ → B} {h j : ℕ}
    {σ : Bool} {p : CodedSpace a L} (hp : p ∈ W (t ++ code a L i z h j σ))
    (hq : p ∈ W (t ++ b :: r)) : a i j = b.1 := by
  have hp' : p ∈ W (t ++ [(a i j, σ)]) := W_head hp
  have hq' : p ∈ W (t ++ [b]) := W_head hq
  have hl : (t ++ [(a i j, σ)]).length = (t ++ [b]).length := by
    simp only [List.length_append, List.length_cons, List.length_nil]
  have h1 : t ++ [(a i j, σ)] = t ++ [b] := eq_of_mem hp' hq' hl
  have h2 : [(a i j, σ)] = [b] := List.append_cancel_left h1
  have h3 : (a i j, σ) = b := (List.cons.inj h2).1
  have h4 := congrArg Prod.fst h3
  exact h4

theorem exists_N_disjoint (ha : ∀ i, Function.Injective (a i)) (t : List (B × Bool)) (i : I)
    (z : ℕ → B) (v : List (B × Bool)) (hv : t.length < v.length) :
    ∃ h, ∀ p : CodedSpace a L, p ∈ N h t i z → p ∈ W v → False := by
  by_cases htv : t <+: v
  · obtain ⟨r, rfl⟩ := htv
    cases r with
    | nil =>
      exfalso
      rw [List.append_nil] at hv
      exact lt_irrefl _ hv
    | cons b r =>
      by_cases hj : ∃ j, a i j = b.1
      · obtain ⟨j₀, hj₀⟩ := hj
        refine ⟨j₀ + 1, ?_⟩
        intro p hp hq
        rcases hp with ⟨u, hu, _⟩ | ⟨j, hj, σ, hp⟩
        · rw [hu] at hq
          exact second_not_mem hv hq
        · have h1 : a i j = b.1 := code_head hp hq
          have h2 : j = j₀ := ha i (h1.trans hj₀.symm)
          omega
      · refine ⟨0, ?_⟩
        intro p hp hq
        rcases hp with ⟨u, hu, _⟩ | ⟨j, _, σ, hp⟩
        · rw [hu] at hq
          exact second_not_mem hv hq
        · exact hj ⟨j, code_head hp hq⟩
  · refine ⟨0, ?_⟩
    intro p hp hq
    have hp' : p ∈ W t := N_subset_W 0 t i z hp
    rcases prefix_or_prefix hp' hq with h1 | h1
    · exact htv h1
    · have h2 : v.length ≤ t.length := pfx_length h1
      omega

theorem N_inter {h : ℕ} {t : List (B × Bool)} {i i' : I} {z z' : ℕ → B} {r : CodedSpace a L}
    (h1 : r ∈ N h t i z) (h2 : r ∈ N h t i' z') :
    (i = i' ∧ ∀ k < h, z k = z' k) ∨
      ∃ (j j' : ℕ) (σ σ' : Bool), code a L i z h j σ = code a L i' z' h j' σ' := by
  rcases h1 with ⟨u, hu, hz⟩ | ⟨j, _, σ, h1⟩
  · rcases h2 with ⟨u', hu', hz'⟩ | ⟨j', _, σ', h2⟩
    · have h3 : (second t i u : CodedSpace a L) = second t i' u' := hu.symm.trans hu'
      cases h3
      exact Or.inl ⟨rfl, fun k hk => (hz k hk).symm.trans (hz' k hk)⟩
    · rw [hu] at h2
      exact absurd h2 (second_not_mem (length_lt_code t i' z' h j' σ'))
  · rcases h2 with ⟨u', hu', _⟩ | ⟨j', _, σ', h2⟩
    · rw [hu'] at h1
      exact absurd h1 (second_not_mem (length_lt_code t i z h j σ))
    · have hl : (t ++ code a L i z h j σ).length = (t ++ code a L i' z' h j' σ').length := by
        rw [List.length_append, List.length_append, code_length, code_length]
      have h3 : t ++ code a L i z h j σ = t ++ code a L i' z' h j' σ' := eq_of_mem h1 h2 hl
      exact Or.inr ⟨j, j', σ, σ', List.append_cancel_left h3⟩

/-! ### Separation of points -/

/-- the points `p` and `q` have disjoint open neighbourhoods -/
def Apart (p q : CodedSpace a L) : Prop :=
  ∃ U V : Set (CodedSpace a L), IsOpen U ∧ IsOpen V ∧ p ∈ U ∧ q ∈ V ∧ Disjoint U V

theorem apart_symm {p q : CodedSpace a L} (h : Apart p q) : Apart q p := by
  obtain ⟨U, V, hU, hV, hp, hq, hd⟩ := h
  exact ⟨V, U, hV, hU, hq, hp, hd.symm⟩

theorem apart_of {U V : Set (CodedSpace a L)} {p q : CodedSpace a L} (hU : IsOpen U)
    (hV : IsOpen V) (hp : p ∈ U) (hq : q ∈ V) (h : ∀ r, r ∈ U → r ∈ V → False) : Apart p q :=
  ⟨U, V, hU, hV, hp, hq, Set.disjoint_left.2 (fun r h1 h2 => h r h1 h2)⟩

theorem apart_first_first {x y : ℕ → B × Bool} (hxy : x ≠ y) :
    Apart (first x : CodedSpace a L) (first y) := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hxy
  refine apart_of (isOpen_W (pre x (k + 1))) (isOpen_W (pre y (k + 1)))
    (first_mem_pre x (k + 1)) (first_mem_pre y (k + 1)) ?_
  intro r h1 h2
  have hl : (pre x (k + 1)).length = (pre y (k + 1)).length := by
    rw [pre_length, pre_length]
  have h3 : pre x (k + 1) = pre y (k + 1) := eq_of_mem h1 h2 hl
  exact hk (pre_last h3)

theorem apart_first_second (ha : ∀ i, Function.Injective (a i)) (x : ℕ → B × Bool)
    (t : List (B × Bool)) (i : I) (z : ℕ → B) :
    Apart (first x : CodedSpace a L) (second t i z) := by
  have hl : t.length < (pre x (t.length + 1)).length := by
    have h1 : (pre x (t.length + 1)).length = t.length + 1 := pre_length x (t.length + 1)
    omega
  obtain ⟨h, hh⟩ := exists_N_disjoint (L := L) ha t i z (pre x (t.length + 1)) hl
  exact apart_of (isOpen_W (pre x (t.length + 1))) (isOpen_N h t i z)
    (first_mem_pre x (t.length + 1)) (mem_N_self h t i z) (fun r h1 h2 => hh r h2 h1)

theorem apart_of_length_lt (ha : ∀ i, Function.Injective (a i)) {t t' : List (B × Bool)}
    (hl : t.length < t'.length) (i i' : I) (z z' : ℕ → B) :
    Apart (second t i z : CodedSpace a L) (second t' i' z') := by
  obtain ⟨h, hh⟩ := exists_N_disjoint (L := L) ha t i z t' hl
  exact apart_of (isOpen_N h t i z) (isOpen_W t') (mem_N_self h t i z)
    (second_mem_W.2 (pfx_refl t')) hh

theorem apart_of_word_ne {t t' : List (B × Bool)} (hl : t.length = t'.length) (ht : t ≠ t')
    (i i' : I) (z z' : ℕ → B) :
    Apart (second t i z : CodedSpace a L) (second t' i' z') :=
  apart_of (isOpen_W t) (isOpen_W t') (second_mem_W.2 (pfx_refl t))
    (second_mem_W.2 (pfx_refl t')) (fun _ h1 h2 => ht (eq_of_mem h1 h2 hl))

theorem apart_of_index_ne
    (hc : ∀ i i' j j', a i j = a i' j' → L i j = L i' j' → i = i' ∧ j = j')
    (t : List (B × Bool)) {i i' : I} (hi : i ≠ i') (z z' : ℕ → B) :
    Apart (second t i z : CodedSpace a L) (second t i' z') := by
  refine apart_of (isOpen_N 0 t i z) (isOpen_N 0 t i' z') (mem_N_self 0 t i z)
    (mem_N_self 0 t i' z') ?_
  intro r h1 h2
  rcases N_inter h1 h2 with ⟨h3, _⟩ | ⟨j, j', σ, σ', h3⟩
  · exact hi h3
  · obtain ⟨h4, h5, _⟩ := code_inj h3
    exact hi (hc i i' j j' h4 h5).1

theorem apart_of_seq_ne (t : List (B × Bool)) (i : I) {z z' : ℕ → B} (hz : z ≠ z') :
    Apart (second t i z : CodedSpace a L) (second t i z') := by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hz
  refine apart_of (isOpen_N (k + 1) t i z) (isOpen_N (k + 1) t i z') (mem_N_self (k + 1) t i z)
    (mem_N_self (k + 1) t i z') ?_
  intro r h1 h2
  rcases N_inter h1 h2 with ⟨_, h3⟩ | ⟨j, j', σ, σ', h3⟩
  · exact hk (h3 k (Nat.lt_succ_self k))
  · exact hk (pre_last (code_inj h3).2.2)

/-- the space is a Hausdorff space if the pair `(a i j, L i j)` determines `i` and `j` -/
theorem t2Space (hc : ∀ i i' j j', a i j = a i' j' → L i j = L i' j' → i = i' ∧ j = j')
    (ha : ∀ i, Function.Injective (a i)) : T2Space (CodedSpace a L) := by
  have key : ∀ p q : CodedSpace a L, p ≠ q → Apart p q := by
    intro p q hpq
    rcases p with (x | ⟨t, i, z⟩)
    · rcases q with (y | ⟨t', i', z'⟩)
      · exact apart_first_first (fun h => hpq (by rw [h]))
      · exact apart_first_second ha x t' i' z'
    · rcases q with (y | ⟨t', i', z'⟩)
      · exact apart_symm (apart_first_second ha y t i z)
      · rcases lt_trichotomy t.length t'.length with hl | hl | hl
        · exact apart_of_length_lt ha hl i i' z z'
        · by_cases ht : t = t'
          · subst ht
            by_cases hi : i = i'
            · subst hi
              exact apart_of_seq_ne _ _ (fun h => hpq (by rw [h]))
            · exact apart_of_index_ne hc _ hi _ _
          · exact apart_of_word_ne hl ht i i' z z'
        · exact apart_symm (apart_of_length_lt ha hl i' i z' z)
  constructor
  intro p q hpq
  exact key p q hpq

end CodedSpace

/-! ## The limit property of coded spaces -/

/-- Alternating choice from two large sets of pairs. Every pair forbids countably many letters for the later pairs. -/
theorem exists_pairs {A : Type*} {P Q : Set (A × A)} (hP : Large P) (hQ : Large Q)
    (G : A → A → Set A) (hG : ∀ c e, (G c e).Countable) :
    ∃ c e : ℕ → A, (∀ n, (c (2 * n), e (2 * n)) ∈ P) ∧ (∀ n, (c (2 * n + 1), e (2 * n + 1)) ∈ Q) ∧
      ∀ m n, m < n → c n ∉ G (c m) (e m) ∧ e n ∉ G (c m) (e m) := by
  classical
  have h1 : ∀ (C : {C : Set A // C.Countable}) (b : Prop), ∃ p : A × A,
      (b → p ∈ P) ∧ (¬ b → p ∈ Q) ∧ p.1 ∉ C.1 ∧ p.2 ∉ C.1 := by
    intro C b
    by_cases hb : b
    · obtain ⟨c, e, h1, h2, h3⟩ := hP C.1 C.2
      exact ⟨(c, e), fun _ => h1, fun h => absurd hb h, h2, h3⟩
    · obtain ⟨c, e, h1, h2, h3⟩ := hQ C.1 C.2
      exact ⟨(c, e), fun h => absurd h hb, fun _ => h1, h2, h3⟩
  choose f hf1 hf2 hf3 hf4 using h1
  let st : ℕ → {C : Set A // C.Countable} := fun n =>
    Nat.rec (⟨∅, countable_empty⟩ : {C : Set A // C.Countable})
      (fun n C => ⟨C.1 ∪ G (f C (Even n)).1 (f C (Even n)).2, C.2.union (hG _ _)⟩) n
  have hst : ∀ n, (st (n + 1)).1 = (st n).1 ∪ G (f (st n) (Even n)).1 (f (st n) (Even n)).2 := fun n => rfl
  have hmono : ∀ m n, m < n → G (f (st m) (Even m)).1 (f (st m) (Even m)).2 ⊆ (st n).1 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rw [hst]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hmn with h | rfl
      · exact (ih h).trans subset_union_left
      · exact subset_union_right
  refine ⟨fun n => (f (st n) (Even n)).1, fun n => (f (st n) (Even n)).2, fun n => ?_, fun n => ?_, fun m n h => ?_⟩
  · exact hf1 _ _ (even_two_mul n)
  · exact hf2 _ _ (by simp)
  · exact ⟨fun h1 => hf3 _ _ (hmono m n h h1), fun h1 => hf4 _ _ (hmono m n h h1)⟩

namespace CodedSpace

variable {B I : Type*} {a L : I → ℕ → B}

theorem exists_W_subset (x : ℕ → B × Bool) (U : Set (CodedSpace a L)) (hU : U ∈ 𝓝 (first x)) :
    ∃ n, W (pre x n) ⊆ U := by
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.1 hU
  obtain ⟨n, hn⟩ := (isOpen_def.1 hVo).1 x hx
  exact ⟨n, hn.trans hV⟩

theorem exists_N_subset (t : List (B × Bool)) (i : I) (z : ℕ → B) (U : Set (CodedSpace a L))
    (hU : U ∈ 𝓝 (second t i z)) : ∃ h, N h t i z ⊆ U := by
  obtain ⟨V, hV, hVo, hx⟩ := mem_nhds_iff.1 hU
  obtain ⟨n, hn⟩ := (isOpen_def.1 hVo).2 t i z hx
  exact ⟨n, hn.trans hV⟩

theorem first_injective : Function.Injective (first : (ℕ → B × Bool) → CodedSpace a L) := by
  intro x y h
  injection h

theorem first_app_mem (s : List (B × Bool)) (t : ℕ → B × Bool) : (first (app s t) : CodedSpace a L) ∈ W s :=
  pre_app_self s t

/-- the tail `(l, -σ), (z 0, -σ), (z 1, -σ), …` -/
def tail (l : B) (z : ℕ → B) (σ : Bool) : ℕ → B × Bool := cons (l, !σ) (fun k => (z k, !σ))

theorem pre_map (z : ℕ → B) (σ : Bool) (k : ℕ) :
    pre (fun k => (z k, σ)) k = (pre z k).map (fun b => (b, σ)) := by
  simp [pre, Function.comp_def]

theorem first_mem_N {t : List (B × Bool)} {i : I} {z : ℕ → B} {h j : ℕ} (hj : h ≤ j) (σ : Bool) :
    (first (app t (cons (a i j, σ) (tail (L i j) z σ))) : CodedSpace a L) ∈ N h t i z := by
  refine Or.inr ⟨j, hj, σ, ?_⟩
  rw [first_mem_W]
  have h1 : (t ++ code a L i z h j σ).length = t.length + (h + 1 + 1) := by
    simp [code, pre_length]
  rw [h1, pre_app, pre_cons, tail, pre_cons, pre_map]
  rfl

/-- The limit property for coded spaces. -/
theorem limitProperty [Uncountable B]
    (hstar : ∀ R G : Set B, R.Countable → R.Infinite → G.Countable → ∃ i, ∀ b ∈ R, ∃ j, a i j = b ∧ L i j ∉ G) :
    LimitProperty (first : (ℕ → B × Bool) → CodedSpace a L) W := by
  classical
  intro s s' _ _ P Q hP hQ F hF
  obtain ⟨c, e, hcP, hcQ, hce⟩ := exists_pairs hP hQ
    (fun c e => {x | x.1 = c.1 ∨ x.1 = e.1}) (by
      intro c e
      refine (Set.Finite.subset (Set.toFinite {(c.1, true), (c.1, false), (e.1, true), (e.1, false)}) ?_).countable
      rintro ⟨x, σ⟩ (h | h) <;> cases σ <;> simp_all)
  have hc : Function.Injective fun n => (c n).1 := by
    intro m n h
    rcases lt_trichotomy m n with h1 | h1 | h1
    · exact absurd (Or.inl h.symm) (hce m n h1).1
    · exact h1
    · exact absurd (Or.inl h) (hce n m h1).1
  have he : Function.Injective fun n => (e n).1 := by
    intro m n h
    rcases lt_trichotomy m n with h1 | h1 | h1
    · exact absurd (Or.inr h.symm) (hce m n h1).2
    · exact h1
    · exact absurd (Or.inr h) (hce n m h1).2
  -- the parameter
  obtain ⟨i, hi⟩ := hstar (range (fun n => (c n).1) ∪ range (fun n => (e n).1))
    (⋃ n, Prod.fst '' (F (c n) (e n) [] [])) ((countable_range _).union (countable_range _))
    ((infinite_range_of_injective hc).mono subset_union_left)
    (countable_iUnion fun n => (hF _ _ _ _).image _)
  have h1 : ∀ n, ∃ j, a i j = (c n).1 ∧ L i j ∉ ⋃ n, Prod.fst '' (F (c n) (e n) [] []) :=
    fun n => hi _ (Or.inl ⟨n, rfl⟩)
  have h2 : ∀ n, ∃ j, a i j = (e n).1 ∧ L i j ∉ ⋃ n, Prod.fst '' (F (c n) (e n) [] []) :=
    fun n => hi _ (Or.inr ⟨n, rfl⟩)
  choose j hj hjL using h1
  choose j' hj' hjL' using h2
  -- the tails
  have h3 : ∀ C : Set B, C.Countable → ∃ b, b ∉ C := by
    intro C hC
    by_contra h
    push Not at h
    exact not_countable (α := B) (countable_univ_iff.1 (hC.mono fun x _ => h x))
  let H : List B → List B → Set B := fun u v => ⋃ n, Prod.fst '' (F (c n) (e n)
    ((L i (j n), !(c n).2) :: u.map (fun b => (b, !(c n).2))) ((L i (j' n), !(e n).2) :: v.map (fun b => (b, !(e n).2))))
  have hH : ∀ u v, (H u v).Countable := fun u v => countable_iUnion fun n => (hF _ _ _ _).image _
  obtain ⟨z, z', hz⟩ := exists_seq (fun u v b b' => b ∉ H u v ∧ b' ∉ H u v ∧ b ≠ b') (by
    intro u v
    obtain ⟨b, hb⟩ := h3 _ (hH u v)
    obtain ⟨b', hb'⟩ := h3 _ ((hH u v).insert b)
    exact ⟨b, b', hb, fun h => hb' (mem_insert_of_mem _ h), fun h => hb' (h ▸ mem_insert _ _)⟩)
  have hfol : ∀ n, Follows (F (c n) (e n)) (tail (L i (j n)) z (c n).2) (tail (L i (j' n)) z' (e n).2) := by
    intro n k
    cases k with
    | zero =>
      exact ⟨fun h => hjL n (mem_iUnion.2 ⟨n, _, h, rfl⟩), fun h => hjL' n (mem_iUnion.2 ⟨n, _, h, rfl⟩)⟩
    | succ k =>
      rw [tail, tail, pre_cons, pre_cons, pre_map, pre_map]
      exact ⟨fun h => (hz k).1 (mem_iUnion.2 ⟨n, _, h, rfl⟩), fun h => (hz k).2.1 (mem_iUnion.2 ⟨n, _, h, rfl⟩)⟩
  -- the indices tend to infinity
  have hinf : ∀ h h' : ℕ, ∃ m, ∀ n, m ≤ n → h ≤ j n ∧ h' ≤ j' n := by
    have h4 : ∀ (g : ℕ → ℕ), Function.Injective g → ∀ h : ℕ, ∃ m, ∀ n, m ≤ n → h ≤ g n := by
      intro g hg h
      have h5 := (Nat.cofinite_eq_atTop ▸ hg.tendsto_cofinite : Filter.Tendsto g Filter.atTop Filter.atTop)
      exact Filter.eventually_atTop.1 (h5.eventually_ge_atTop h)
    have hjinj : Function.Injective j := fun m n h => hc (by
      show (c m).1 = (c n).1
      rw [← hj, ← hj, h])
    have hjinj' : Function.Injective j' := fun m n h => he (by
      show (e m).1 = (e n).1
      rw [← hj', ← hj', h])
    intro h h'
    obtain ⟨m, hm⟩ := h4 j hjinj h
    obtain ⟨m', hm'⟩ := h4 j' hjinj' h'
    exact ⟨max m m', fun n hn => ⟨hm n ((le_max_left _ _).trans hn), hm' n ((le_max_right _ _).trans hn)⟩⟩
  have hmem : ∀ U ∈ 𝓝 (second s i z : CodedSpace a L), ∀ V ∈ 𝓝 (second s' i z' : CodedSpace a L), ∃ m, ∀ n, m ≤ n →
      first (app s (cons (c n) (tail (L i (j n)) z (c n).2))) ∈ U ∧
      first (app s' (cons (e n) (tail (L i (j' n)) z' (e n).2))) ∈ V := by
    intro U hU V hV
    obtain ⟨h, hh⟩ := exists_N_subset _ _ _ _ hU
    obtain ⟨h', hh'⟩ := exists_N_subset _ _ _ _ hV
    obtain ⟨m, hm⟩ := hinf h h'
    refine ⟨m, fun n hn => ⟨hh ?_, hh' ?_⟩⟩
    · have h5 : c n = (a i (j n), (c n).2) := by rw [hj]
      have h6 := first_mem_N (a := a) (L := L) (t := s) (i := i) (z := z) (hm n hn).1 (c n).2
      rwa [← h5] at h6
    · have h5 : e n = (a i (j' n), (e n).2) := by rw [hj']
      have h6 := first_mem_N (a := a) (L := L) (t := s') (i := i) (z := z') (hm n hn).2 (e n).2
      rwa [← h5] at h6
  refine ⟨second s i z, List.prefix_refl s, second s' i z', List.prefix_refl s', ?_, ?_, ?_⟩
  · intro h
    injection h with _ _ h
    exact (hz 0).2.2 (congrFun h 0)
  · intro U hU V hV
    obtain ⟨m, hm⟩ := hmem U hU V hV
    exact ⟨_, _, _, _, hcP m, hfol _, (hm (2 * m) (by omega)).1, (hm (2 * m) (by omega)).2⟩
  · intro U hU V hV
    obtain ⟨m, hm⟩ := hmem U hU V hV
    exact ⟨_, _, _, _, hcQ m, hfol _, (hm (2 * m + 1) (by omega)).1, (hm (2 * m + 1) (by omega)).2⟩

end CodedSpace

/-! ## Kulesza's space -/

open Order

section Words

variable {A A' : Type*}

theorem app_length_add (s : List A) (t : ℕ → A) (k : ℕ) : app s t (s.length + k) = t k := by
  induction s with
  | nil => simp [app_nil]
  | cons c s ih =>
    have h : (c :: s).length + k = (s.length + k) + 1 := by simp only [List.length_cons]; ring
    rw [h, app_cons]
    exact ih

theorem map_app (f : A → A') (s : List A) (t : ℕ → A) :
    (fun n => f (app s t n)) = app (s.map f) (fun n => f (t n)) := by
  induction s with
  | nil => rfl
  | cons c s ih =>
    rw [List.map_cons, app_cons, app_cons, ← ih]
    funext n
    cases n <;> rfl

theorem app_of_lt (p : A → Prop) (s : List A) (t : ℕ → A) (hs : ∀ a ∈ s, p a) :
    ∀ n < s.length, p (app s t n) := by
  induction s with
  | nil => intro n hn; simp at hn
  | cons c s ih =>
    intro n hn
    rw [app_cons]
    cases n with
    | zero => exact hs c List.mem_cons_self
    | succ n => exact ih (fun a ha => hs a (List.mem_cons_of_mem _ ha)) n (by simpa using hn)

theorem pre_comp (f : A → A') (t : ℕ → A) (k : ℕ) : pre (fun n => f (t n)) k = (pre t k).map f := by
  simp [pre, Function.comp_def]

theorem continuous_app_cons [TopologicalSpace A] (s : List A) (t : ℕ → A) :
    Continuous fun c : A => app s (cons c t) := by
  induction s with
  | nil =>
    refine continuous_pi fun n => ?_
    cases n with
    | zero => exact continuous_id
    | succ n => exact continuous_const
  | cons d s ih =>
    refine continuous_pi fun n => ?_
    cases n with
    | zero => exact continuous_const
    | succ n => exact (continuous_apply n).comp ih

end Words

namespace Kulesza

/-- the ordinary letters: countable ordinals that are not limits -/
abbrev Letter : Type 1 := {β : Ordinal.{0} // β < ω₁ ∧ ¬ IsSuccLimit β}

/-- What we need about the subspace `X` of the product: it contains all sequences of ordinary letters and
certain sequences with one limit letter. -/
structure Rich (X : Set (ℕ → Ordinal.{0})) : Prop where
  ordinary : ∀ x : ℕ → Letter, (fun n => (x n).1) ∈ X
  exceptional : ∀ (s : List Letter) (γ : Ordinal.{0}) (t : ℕ → Letter), s ≠ [] → IsSuccLimit γ → γ < ω₁ →
    (t 0).1 = γ + s.length → (∀ n, ∃ α, IsSuccLimit α ∧ (t (n + 1)).1 = α + s.length) →
    app (s.map Subtype.val) (cons γ (fun n => (t n).1)) ∈ X

variable {X : Set (ℕ → Ordinal.{0})}

/-- the ordinary point given by a sequence of ordinary letters -/
def pt (hX : Rich X) (x : ℕ → Letter) : X := ⟨fun n => (x n).1, hX.ordinary x⟩

/-- the points that begin with the word `s` -/
def W (s : List Letter) : Set X := {y | pre y.1 s.length = s.map Subtype.val}

theorem pt_injective (hX : Rich X) : Function.Injective (pt hX) := by
  intro x y h
  have h1 := congrArg Subtype.val h
  funext n
  exact Subtype.ext (congrFun h1 n)

theorem pt_app_mem (hX : Rich X) (s : List Letter) (t : ℕ → Letter) : pt hX (app s t) ∈ (W s : Set X) := by
  show pre (fun n => (app s t n).1) s.length = s.map Subtype.val
  rw [pre_comp, pre_app_self]

theorem W_append (s s' : List Letter) : (W (s ++ s') : Set X) ⊆ W s := by
  intro y (hy : pre y.1 (s ++ s').length = (s ++ s').map Subtype.val)
  show pre y.1 s.length = s.map Subtype.val
  have h1 := congrArg (List.take s.length) hy
  rwa [take_pre _ (by simp), List.map_append, List.take_left' (by simp)] at h1

theorem exists_W_subset (hX : Rich X) (x : ℕ → Letter) (U : Set X) (hU : U ∈ 𝓝 (pt hX x)) :
    ∃ n, W (pre x n) ⊆ U := by
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype X (pt hX x) U).1 hU
  rw [nhds_pi, Filter.mem_pi] at hV
  obtain ⟨F, hF, u, hu, hFu⟩ := hV
  obtain ⟨m, hm⟩ := hF.bddAbove
  refine ⟨m + 1, fun y hy => hVU (hFu fun k hk => ?_)⟩
  have h1 : pre y.1 (m + 1) = pre (fun n => (x n).1) (m + 1) := by
    have h2 : pre y.1 (pre x (m + 1)).length = (pre x (m + 1)).map Subtype.val := hy
    rwa [pre_length, ← pre_comp Subtype.val] at h2
  have h3 : y.1 k = (x k).1 := by
    have h4 := congrArg (fun l : List Ordinal => l[k]?) h1
    have h5 : k < m + 1 := Nat.lt_succ_of_le (hm hk)
    simpa [pre, List.getElem?_map, List.getElem?_range h5] using h4
  rw [h3]
  exact mem_of_mem_nhds (hu k)

theorem countable_Iic_letter {β : Ordinal.{0}} (hβ : β < ω₁) : {x : Letter | x.1 ≤ β}.Countable := by
  have h1 : succ β < ω₁ := (Cardinal.isSuccLimit_omega 1).succ_lt hβ
  have h2 : (Subtype.val '' {x : Letter | x.1 ≤ β}).Countable := by
    refine (Cardinal.countable_Iio_of_lt_omega_one h1).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    exact lt_succ_of_le (show x.1 ≤ β from hx)
  exact countable_of_injective_of_countable_image Subtype.val_injective.injOn h2

theorem exists_bound {C : Set Letter} (hC : C.Countable) : ∃ β < ω₁, ∀ x ∈ C, x.1 ≤ β := by
  have : Countable C := hC.to_subtype
  refine ⟨⨆ x : C, x.1.1, iSup_lt_omega_one fun x => x.1.2.1, fun x hx => ?_⟩
  exact Ordinal.le_iSup (fun x : C => x.1.1) ⟨x, hx⟩

theorem not_limit_add {α : Ordinal.{0}} {n : ℕ} (hn : 1 ≤ n) : ¬ IsSuccLimit (α + n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : α + ((1 + k : ℕ) : Ordinal.{0}) = succ (α + k) := by
    rw [add_comm 1 k, Nat.cast_add, Nat.cast_one, ← add_assoc]
    rfl
  rw [h]
  exact not_isSuccLimit_succ _

theorem add_nat_lt {α : Ordinal.{0}} (hα : α < ω₁) (n : ℕ) : α + n < ω₁ :=
  isPrincipal_add_omega 1 hα ((natCast_lt_omega0 n).trans omega0_lt_omega_one)

/-- above every countable ordinal there is a letter `α + n` with a limit `α` -/
theorem exists_tail_letter {n : ℕ} (hn : 1 ≤ n) {C : Set Letter} (hC : C.Countable) :
    ∃ x : Letter, x ∉ C ∧ ∃ α, IsSuccLimit α ∧ x.1 = α + n := by
  obtain ⟨β, hβ, h1⟩ := exists_bound hC
  have h2 : β + ω < ω₁ := isPrincipal_add_omega 1 hβ omega0_lt_omega_one
  refine ⟨⟨β + ω + n, add_nat_lt h2 n, not_limit_add hn⟩, fun h => ?_, β + ω, isSuccLimit_add _ isSuccLimit_omega0, rfl⟩
  have h3 : β + ω + n ≤ β := h1 _ h
  have h4 : β < β + ω := lt_add_of_pos_right _ omega0_pos
  exact absurd (h4.trans_le (le_self_add.trans h3)) (lt_irrefl _)

instance : Uncountable Letter := by
  refine ⟨fun h => ?_⟩
  obtain ⟨x, hx, -⟩ := exists_tail_letter (n := 1) le_rfl (countable_univ (α := Letter))
  exact hx (mem_univ x)

/-- The limit property for Kulesza's space. -/
theorem limitProperty (hX : Rich X) : LimitProperty (pt hX) W := by
  classical
  intro s s' hs hl P Q hP hQ F hF
  have hn : 1 ≤ s.length := List.length_pos_iff.2 hs
  have hs' : s' ≠ [] := by
    intro h
    rw [h] at hl
    simp at hl
    exact hs hl
  -- the pairs, in increasing order
  have hb : ∀ c e : Letter, ∃ β < ω₁, c.1 ≤ β ∧ e.1 ≤ β ∧ ∀ x ∈ F c e [] [], x.1 ≤ β := by
    intro c e
    obtain ⟨β, h1, h2⟩ := exists_bound (((hF c e [] []).insert c).insert e)
    exact ⟨β, h1, h2 _ (by simp), h2 _ (by simp), fun x hx => h2 _ (by simp [hx])⟩
  choose b hb1 hb2 hb3 hb4 using hb
  obtain ⟨c, e, hcP, hcQ, hce⟩ := exists_pairs hP hQ (fun c e => {x | x.1 ≤ b c e})
    (fun c e => countable_Iic_letter (hb1 c e))
  have hc1 : ∀ m n, m < n → b (c m) (e m) < (c n).1 := fun m n h => not_le.1 (hce m n h).1
  have he1 : ∀ m n, m < n → b (c m) (e m) < (e n).1 := fun m n h => not_le.1 (hce m n h).2
  -- the limit letter
  set γ : Ordinal.{0} := ⨆ n, (c n).1 with hγ
  have hcγ : ∀ n, (c n).1 ≤ γ := fun n => Ordinal.le_iSup (fun n => (c n).1) n
  have hcγ' : ∀ n, (c n).1 < γ := fun n => ((hb2 _ _).trans_lt (hc1 n (n + 1) (Nat.lt_succ_self n))).trans_le (hcγ _)
  have hbγ : ∀ n, b (c n) (e n) < γ := fun n => (hc1 n (n + 1) (Nat.lt_succ_self n)).trans_le (hcγ _)
  have heγ : ∀ n, (e n).1 ≤ γ := fun n => (hb3 _ _).trans (hbγ n).le
  have hγ1 : γ < ω₁ := iSup_lt_omega_one fun n => (c n).2.1
  have hex : ∀ β < γ, ∃ n, β < (c n).1 := fun β hβ => Ordinal.lt_iSup_iff.1 hβ
  have hγlim : IsSuccLimit γ := by
    rw [Ordinal.isSuccLimit_iff]
    refine ⟨(bot_le.trans_lt (hcγ' 0)).ne', isSuccPrelimit_iff_succ_lt.2 fun β hβ => ?_⟩
    obtain ⟨n, h1⟩ := hex β hβ
    exact (succ_le_of_lt h1).trans_lt (hcγ' n)
  have hlim : ∀ u ∈ 𝓝 γ, ∃ m, ∀ n, m ≤ n → (c n).1 ∈ u ∧ (e n).1 ∈ u := by
    intro u hu
    obtain ⟨l, h1, h2⟩ := exists_Ioc_subset_of_mem_nhds hu ⟨_, hcγ' 0⟩
    obtain ⟨m, hm⟩ := hex l h1
    refine ⟨m + 1, fun n hn => ⟨h2 ⟨?_, hcγ n⟩, h2 ⟨?_, heγ n⟩⟩⟩
    · exact (hm.trans_le (hb2 _ _)).trans (hc1 m n hn)
    · exact (hm.trans_le (hb2 _ _)).trans (he1 m n hn)
  -- the tails
  let g : Letter := ⟨γ + s.length, add_nat_lt hγ1 _, not_limit_add hn⟩
  let H : List Letter → List Letter → Set Letter := fun u v => ⋃ n, F (c n) (e n) (g :: u) (g :: v)
  have hH : ∀ u v, (H u v).Countable := fun u v => countable_iUnion fun n => hF _ _ _ _
  obtain ⟨z, z', hz⟩ := exists_seq (fun u v b b' => (b ∉ H u v ∧ ∃ α, IsSuccLimit α ∧ b.1 = α + s.length) ∧
      (b' ∉ H u v ∧ ∃ α, IsSuccLimit α ∧ b'.1 = α + s.length) ∧ b ≠ b') (by
    intro u v
    obtain ⟨b, hb⟩ := exists_tail_letter hn (hH u v)
    obtain ⟨b', hb', hb''⟩ := exists_tail_letter hn ((hH u v).insert b)
    exact ⟨b, b', hb, ⟨fun h => hb' (mem_insert_of_mem _ h), hb''⟩, fun h => hb' (h ▸ mem_insert _ _)⟩)
  have hfol : ∀ n, Follows (F (c n) (e n)) (cons g z) (cons g z') := by
    intro n k
    cases k with
    | zero =>
      have h1 : g ∉ F (c n) (e n) [] [] := by
        intro h
        have h2 : γ + s.length ≤ b (c n) (e n) := hb4 _ _ g h
        exact absurd ((hbγ n).trans_le (le_self_add.trans h2)) (lt_irrefl _)
      exact ⟨h1, h1⟩
    | succ k =>
      rw [pre_cons, pre_cons]
      exact ⟨fun h => (hz k).1.1 (mem_iUnion.2 ⟨n, h⟩), fun h => (hz k).2.1.1 (mem_iUnion.2 ⟨n, h⟩)⟩
  -- the two limit points
  let f : List Letter → (ℕ → Letter) → Ordinal.{0} → ℕ → Ordinal.{0} := fun s z β =>
    app (s.map Subtype.val) (cons β (fun n => (cons g z n).1))
  have hf : ∀ s z, Continuous (f s z) := fun s z => continuous_app_cons _ _
  have hfpt : ∀ (s : List Letter) (z : ℕ → Letter) (x : Letter), (pt hX (app s (cons x (cons g z)))).1 = f s z x.1 := by
    intro s z x
    show (fun n => (app s (cons x (cons g z)) n).1) = _
    rw [map_app Subtype.val]
    congr 1
    funext n
    cases n <;> rfl
  have hp : f s z γ ∈ X := hX.exceptional s γ (cons g z) hs hγlim hγ1 rfl fun n => (hz n).1.2
  have hq : f s' z' γ ∈ X := hX.exceptional s' γ (cons g z') hs' hγlim hγ1 (by rw [← hl]; rfl)
    fun n => by rw [← hl]; exact (hz n).2.1.2
  have hWmem : ∀ (s : List Letter) (z : ℕ → Letter) (h : f s z γ ∈ X), (⟨f s z γ, h⟩ : X) ∈ (W s : Set X) := by
    intro s z h
    show pre (f s z γ) s.length = s.map Subtype.val
    have h1 := pre_app_self (s.map (Subtype.val : Letter → Ordinal.{0})) (cons γ (fun n => (cons g z n).1))
    rwa [List.length_map] at h1
  have hmem : ∀ U ∈ 𝓝 (⟨f s z γ, hp⟩ : X), ∀ V ∈ 𝓝 (⟨f s' z' γ, hq⟩ : X), ∃ m, ∀ n, m ≤ n →
      pt hX (app s (cons (c n) (cons g z))) ∈ U ∧ pt hX (app s' (cons (e n) (cons g z'))) ∈ V := by
    intro U hU V hV
    obtain ⟨U', hU', hUU⟩ := (mem_nhds_subtype X _ U).1 hU
    obtain ⟨V', hV', hVV⟩ := (mem_nhds_subtype X _ V).1 hV
    obtain ⟨m, hm⟩ := hlim _ ((hf s z).continuousAt.preimage_mem_nhds hU')
    obtain ⟨m', hm'⟩ := hlim _ ((hf s' z').continuousAt.preimage_mem_nhds hV')
    refine ⟨max m m', fun n hn => ⟨hUU ?_, hVV ?_⟩⟩
    · show (pt hX (app s (cons (c n) (cons g z)))).1 ∈ U'
      rw [hfpt]
      exact (hm n ((le_max_left _ _).trans hn)).1
    · show (pt hX (app s' (cons (e n) (cons g z')))).1 ∈ V'
      rw [hfpt]
      exact (hm' n ((le_max_right _ _).trans hn)).2
  refine ⟨⟨f s z γ, hp⟩, hWmem s z hp, ⟨f s' z' γ, hq⟩, hWmem s' z' hq, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrFun (congrArg Subtype.val h) (s.length + 2)
    have h2 : ∀ (s : List Letter) (z : ℕ → Letter), f s z γ (s.length + 2) = (z 0).1 := by
      intro s z
      have h3 := app_length_add (s.map (Subtype.val : Letter → Ordinal.{0})) (cons γ (fun n => (cons g z n).1)) 2
      rw [List.length_map] at h3
      exact h3
    have h4 : f s z γ (s.length + 2) = f s' z' γ (s'.length + 2) := by rw [← hl]; exact h1
    rw [h2, h2] at h4
    exact (hz 0).2.2 (Subtype.ext h4)
  · intro U hU V hV
    obtain ⟨m, hm⟩ := hmem U hU V hV
    exact ⟨_, _, _, _, hcP m, hfol _, (hm (2 * m) (by omega)).1, (hm (2 * m) (by omega)).2⟩
  · intro U hU V hV
    obtain ⟨m, hm⟩ := hmem U hU V hV
    exact ⟨_, _, _, _, hcQ m, hfol _, (hm (2 * m + 1) (by omega)).1, (hm (2 * m + 1) (by omega)).2⟩

/-- Kulesza's space has the points that the proof needs. -/
theorem rich_kulesza : Rich kulesza where
  ordinary x := ⟨fun n => (x n).2.1, Or.inl fun n => (x n).2.2⟩
  exceptional s γ t hs hγ hγ1 h0 ht := by
    have hn : 1 ≤ s.length := List.length_pos_iff.2 hs
    have h1 : ∀ k, app (s.map Subtype.val) (cons γ (fun n => (t n).1)) (s.length + k) = cons γ (fun n => (t n).1) k := by
      intro k
      have h2 := app_length_add (s.map (Subtype.val : Letter → Ordinal.{0})) (cons γ (fun n => (t n).1)) k
      rwa [List.length_map] at h2
    have h2 : ∀ n < s.length, app (s.map Subtype.val) (cons γ (fun n => (t n).1)) n < ω₁ ∧
        ¬ IsSuccLimit (app (s.map Subtype.val) (cons γ (fun n => (t n).1)) n) := by
      intro n hn
      refine app_of_lt (fun β => β < ω₁ ∧ ¬ IsSuccLimit β) _ _ ?_ n (by simpa using hn)
      intro a ha
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha
      exact x.2
    refine ⟨fun n => ?_, Or.inr ⟨s.length, hn, fun n hn => (h2 n hn).2, ?_, ?_, fun n hn => ?_⟩⟩
    · rcases lt_or_ge n s.length with h | h
      · exact (h2 n h).1
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
        rw [h1]
        cases k with
        | zero => exact hγ1
        | succ k => exact (t k).2.1
    · have h3 := h1 0
      rw [add_zero] at h3
      rw [h3]
      exact hγ
    · have h3 := h1 0
      rw [add_zero] at h3
      rw [h1 1, h3]
      exact h0
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show s.length + 2 + k = s.length + (k + 1 + 1) by ring, h1]
      exact Or.inl (ht k)

end Kulesza

/-! ## The main statements -/

/-! ### From selections to relations -/

section Relation

variable {X : Type*} [TopologicalSpace X]

omit [TopologicalSpace X] in
theorem pair_mem (x b : X) : ({x, b} : Set X) ∈ finiteFamily X 2 :=
  ⟨⟨x, Or.inl rfl⟩, (Set.encard_insert_le ({b} : Set X) x).trans (by
    rw [Set.encard_singleton]; norm_num)⟩

attribute [local instance] TopologicalSpace.vietoris in
/-- The value at a pair depends continuously on the two points. -/
theorem eventually_pair {f : Set X → X} (hf : IsSelection (finiteFamily X 2) f) (x b : X) {O : Set X}
    (hO : IsOpen O) (hfO : f {x, b} ∈ O) : ∃ U ∈ 𝓝 x, ∃ V ∈ 𝓝 b, ∀ x' ∈ U, ∀ b' ∈ V, f {x', b'} ∈ O := by
  have h1 : ∀ᶠ B in 𝓝 ({x, b} : Set X), B ∈ finiteFamily X 2 → f B ∈ O := by
    have h2 := hf.1 _ (pair_mem x b)
    have h3 := h2 (hO.mem_nhds hfO)
    rw [Filter.mem_map, mem_nhdsWithin_iff_eventually] at h3
    simpa using h3
  obtain ⟨O', hO'O, hO', hR⟩ := mem_nhds_iff.1 h1
  obtain ⟨B, hB, hvB, hBO⟩ :=
    TopologicalSpace.vietoris.isTopologicalBasis.exists_subset_of_mem_open hR hO'
  obtain ⟨u, ⟨hu, huo⟩, rfl⟩ := hB
  obtain ⟨h1, h2⟩ := hvB
  have hU : ∀ y : X, (⋂ U ∈ {U ∈ u | y ∈ U}, U) ∈ 𝓝 y := by
    intro y
    refine ((hu.subset (Set.sep_subset _ _)).isOpen_biInter fun U hU => huo U hU.1).mem_nhds ?_
    exact mem_iInter₂.2 fun U hU => hU.2
  refine ⟨_, hU x, _, hU b, fun x' hx' b' hb' => hO'O (hBO ⟨?_, ?_⟩) (pair_mem x' b')⟩
  · rintro y (rfl | rfl)
    · obtain ⟨U, hU, hxU⟩ := h1 (Or.inl rfl : x ∈ ({x, b} : Set X))
      exact ⟨U, hU, mem_iInter₂.1 hx' U ⟨hU, hxU⟩⟩
    · obtain ⟨U, hU, hxU⟩ := h1 (Or.inr rfl : b ∈ ({x, b} : Set X))
      exact ⟨U, hU, mem_iInter₂.1 hb' U ⟨hU, hxU⟩⟩
  · intro U hU
    obtain ⟨y, hy, hyU⟩ := h2 U hU
    rcases hy with rfl | rfl
    · exact ⟨x', Or.inl rfl, mem_iInter₂.1 hx' U ⟨hU, hyU⟩⟩
    · exact ⟨b', Or.inr rfl, mem_iInter₂.1 hb' U ⟨hU, hyU⟩⟩

theorem exists_relation_univ [T2Space X] (h : HasSelection (finiteFamily X 2)) :
    ∃ w : X → X → Prop, (∀ p q, p ≠ q → (w p q ↔ ¬ w q p)) ∧
      ∀ p q, p ≠ q → w p q → ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∀ p' ∈ U, ∀ q' ∈ V, w p' q' := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun p q => f {p, q} = p, fun p q hpq => ?_, fun p q hpq h1 => ?_⟩
  · have h1 : f {p, q} = p ∨ f {p, q} = q := hf.2 _ (pair_mem _ _)
    constructor
    · intro h2 h3
      rw [Set.pair_comm] at h3
      exact hpq (h2.symm.trans h3)
    · intro h2
      rcases h1 with h1 | h1
      · exact h1
      · exact absurd (show f {q, p} = q by rw [Set.pair_comm]; exact h1) h2
  · obtain ⟨U₀, V₀, hU₀, hV₀, hpU, hqV, hd⟩ := t2_separation hpq
    obtain ⟨U, hU, V, hV, h2⟩ := eventually_pair hf p q hU₀ (by rw [h1]; exact hpU)
    refine ⟨U, hU, V ∩ V₀, Filter.inter_mem hV (hV₀.mem_nhds hqV), fun p' hp' q' hq' => ?_⟩
    refine (hf.2 _ (pair_mem _ _)).resolve_right fun h3 => ?_
    have h4 := h2 p' hp' q' hq'.1
    rw [show f {p', q'} = q' from h3] at h4
    exact Set.disjoint_left.1 hd h4 hq'.2

theorem exists_relation {Z : Type*} [TopologicalSpace Z] [T2Space Z] (h : HasSelection (finiteFamily Z 2))
    {O : Set X} (hO : IsOpen O) {g : O → Z} (hg : Continuous g) (hgi : Function.Injective g) :
    ∃ w : X → X → Prop, (∀ p ∈ O, ∀ q ∈ O, p ≠ q → (w p q ↔ ¬ w q p)) ∧
      ∀ p ∈ O, ∀ q ∈ O, p ≠ q → w p q → ∃ U ∈ 𝓝 p, ∃ V ∈ 𝓝 q, ∀ p' ∈ U, ∀ q' ∈ V, w p' q' := by
  obtain ⟨w, h1, h2⟩ := exists_relation_univ h
  refine ⟨fun p q => ∃ (hp : p ∈ O) (hq : q ∈ O), w (g ⟨p, hp⟩) (g ⟨q, hq⟩), ?_, ?_⟩
  · intro p hp q hq hpq
    have hne : g ⟨p, hp⟩ ≠ g ⟨q, hq⟩ := fun h => hpq (congrArg Subtype.val (hgi h))
    constructor
    · rintro ⟨_, _, h3⟩ ⟨_, _, h4⟩
      exact (h1 _ _ hne).1 h3 h4
    · intro h3
      exact ⟨hp, hq, (h1 _ _ hne).2 fun h4 => h3 ⟨hq, hp, h4⟩⟩
  · rintro p hp q hq hpq ⟨_, _, h3⟩
    have hne : g ⟨p, hp⟩ ≠ g ⟨q, hq⟩ := fun h => hpq (congrArg Subtype.val (hgi h))
    obtain ⟨U, hU, V, hV, h4⟩ := h2 _ _ hne h3
    refine ⟨Subtype.val '' (g ⁻¹' U), hO.isOpenEmbedding_subtypeVal.image_mem_nhds.2 (hg.continuousAt.preimage_mem_nhds hU),
      Subtype.val '' (g ⁻¹' V), hO.isOpenEmbedding_subtypeVal.image_mem_nhds.2 (hg.continuousAt.preimage_mem_nhds hV), ?_⟩
    rintro _ ⟨p', hp', rfl⟩ _ ⟨q', hq', rfl⟩
    exact ⟨p'.2, q'.2, h4 _ hp' _ hq'⟩

attribute [local instance] TopologicalSpace.vietoris in
/-- A selection for all nonempty closed sets gives one for the sets with at most two points. -/
theorem hasSelection_two_of_closed [T1Space X] (h : HasSelection (closedFamily X)) :
    HasSelection (finiteFamily X 2) := by
  obtain ⟨f, h1, h2⟩ := h
  have h3 : finiteFamily X 2 ⊆ closedFamily X := by
    rintro S ⟨hS, hS'⟩
    exact ⟨hS, (Set.finite_of_encard_le_coe hS').isClosed⟩
  exact ⟨f, h1.mono h3, fun S hS => h2 S (h3 hS)⟩

/-- The abstract theorem. -/
theorem no_selection {A : Type*} [Uncountable A] {pt : (ℕ → A) → X} {W : List A → Set X}
    (hL : LimitProperty pt W) (hinj : Function.Injective pt) (hpt : ∀ u : List A, ∀ t, pt (app u t) ∈ W u)
    (hW : ∀ u v : List A, W (u ++ v) ⊆ W u) (hN : ∀ x, ∀ U ∈ 𝓝 (pt x), ∃ n, W (pre x n) ⊆ U)
    {O : Set X} (hO : IsOpen O) {x : ℕ → A} (hx : pt x ∈ O)
    {Z : Type*} [TopologicalSpace Z] [T2Space Z] {g : O → Z} (hg : Continuous g) (hgi : Function.Injective g) :
    ¬ HasSelection (finiteFamily Z 2) := by
  intro h
  obtain ⟨w, hw1, hw2⟩ := exists_relation h hO hg hgi
  obtain ⟨n, hn⟩ := hN x O (hO.mem_nhds hx)
  refine core hL hinj hpt hW hN hw1 hw2 (s := pre x (n + 1)) ?_ ?_
  · intro h1
    have h2 := pre_length x (n + 1)
    rw [h1] at h2
    simp at h2
  · rw [pre_succ]
    exact (hW _ _).trans hn

end Relation

/-! ### Ostaszewski's space -/

theorem exists_above {C : Set Omega1} (hC : C.Countable) : ∃ α : Omega1, ω ≤ (α : Ordinal) ∧ ∀ x ∈ C, x < α := by
  have : Countable C := hC.to_subtype
  have h1 : (⨆ x : C, x.1.1) < ω₁ := iSup_lt_omega_one fun x => x.1.2
  refine ⟨⟨(⨆ x : C, x.1.1) + ω, isPrincipal_add_omega 1 h1 omega0_lt_omega_one⟩, le_add_self, fun x hx => ?_⟩
  have h2 : x.1 ≤ ⨆ x : C, x.1.1 := Ordinal.le_iSup (fun x : C => x.1.1) ⟨x, hx⟩
  exact h2.trans_lt (lt_add_of_pos_right _ omega0_pos)

instance : Uncountable Omega1 := by
  refine ⟨fun h => ?_⟩
  obtain ⟨α, -, h1⟩ := exists_above (countable_univ (α := Omega1))
  exact lt_irrefl _ (h1 α (mem_univ α))

theorem uncountable_letters {B : Type*} [Uncountable B] : Uncountable (B × Bool) := by
  refine ⟨fun h => ?_⟩
  exact not_countable (α := B) (Function.Injective.countable (f := fun b => (b, true)) fun a b h => by
    injection h)

/-- the enumerations that are used in the definition of Ostaszewski's space -/
def IsEnumeration (e : {α : Omega1 // ω ≤ (α : Ordinal)} → ℕ → Omega1) : Prop :=
  ∀ α, Function.Injective (e α) ∧ range (e α) = {β | β < α.1}

theorem ostaszewski_t2 {e : {α : Omega1 // ω ≤ (α : Ordinal)} → ℕ → Omega1} (he : IsEnumeration e) :
    T2Space (Ostaszewski e) := by
  refine CodedSpace.t2Space (fun i i' j j' h1 h2 => ?_) fun i => (he i).1
  have h3 : i = i' := Subtype.ext h2
  subst h3
  exact ⟨rfl, (he i).1 h1⟩

theorem ostaszewski_limit {e : {α : Omega1 // ω ≤ (α : Ordinal)} → ℕ → Omega1} (he : IsEnumeration e) :
    LimitProperty (CodedSpace.first : (ℕ → Omega1 × Bool) → Ostaszewski e) CodedSpace.W := by
  refine CodedSpace.limitProperty ?_
  intro R G hR _ hG
  obtain ⟨α, h1, h2⟩ := exists_above (hR.union hG)
  refine ⟨⟨α, h1⟩, fun b hb => ?_⟩
  have h3 : b ∈ range (e ⟨α, h1⟩) := by
    rw [(he _).2]
    exact h2 b (Or.inl hb)
  obtain ⟨j, hj⟩ := h3
  exact ⟨j, hj, fun h => lt_irrefl _ (h2 α (Or.inr h))⟩

theorem ostaszewski_no_selection {e : {α : Omega1 // ω ≤ (α : Ordinal)} → ℕ → Omega1} (he : IsEnumeration e)
    {O : Set (Ostaszewski e)} (hO : IsOpen O) (hne : O.Nonempty) {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {g : O → Z} (hg : Continuous g) (hgi : Function.Injective g) : ¬ HasSelection (finiteFamily Z 2) := by
  have := uncountable_letters (B := Omega1)
  have : Nonempty Omega1 := ⟨⟨0, omega_pos 1⟩⟩
  obtain ⟨x, hx⟩ := CodedSpace.exists_first_mem hO hne
  exact no_selection (ostaszewski_limit he) CodedSpace.first_injective CodedSpace.first_app_mem
    CodedSpace.W_append CodedSpace.exists_W_subset hO hx hg hgi

/-- There are such enumerations. -/
theorem exists_enumeration : ∃ e, IsEnumeration e := by
  have h1 : ∀ α : {α : Omega1 // ω ≤ (α : Ordinal)}, ∃ f : ℕ → Omega1, Function.Injective f ∧
      range f = {β | β < α.1} := by
    intro α
    have hc : ({β : Omega1 | β < α.1}).Countable := by
      have h2 : (Subtype.val '' {β : Omega1 | β < α.1}).Countable := by
        refine (Cardinal.countable_Iio_of_lt_omega_one α.1.2).mono ?_
        rintro _ ⟨x, hx, rfl⟩
        exact hx
      exact countable_of_injective_of_countable_image Subtype.val_injective.injOn h2
    have hi : ({β : Omega1 | β < α.1}).Infinite := by
      refine (infinite_range_of_injective (f := fun n : ℕ => (⟨n, (natCast_lt_omega0 n).trans omega0_lt_omega_one⟩ : Omega1)) ?_).mono ?_
      · intro m n h
        exact Nat.cast_injective (congrArg Subtype.val h)
      · rintro _ ⟨n, rfl⟩
        exact (natCast_lt_omega0 n).trans_le α.2
    have := hc.to_subtype
    have := hi.to_subtype
    obtain ⟨g⟩ := nonempty_equiv_of_countable (α := ℕ) (β := {β : Omega1 | β < α.1})
    refine ⟨fun n => (g n).1, Subtype.val_injective.comp g.injective, ?_⟩
    ext x
    constructor
    · rintro ⟨n, rfl⟩
      exact (g n).2
    · intro hx
      exact ⟨g.symm ⟨x, hx⟩, by simp⟩
  choose e he using h1
  exact ⟨e, he⟩

/-! ### Roy's space -/

instance : Uncountable PosReal := by
  rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_Ioi_real]
  exact Cardinal.aleph0_lt_continuum

theorem roy_code {J : ∀ r : PosReal, PosReal ≃ {y : InjSeq // r ∈ range y.1}} {r r' : PosReal} (h : r = r')
    {y y' : InjSeq} (hy : r ∈ range y.1) (hy' : r' ∈ range y'.1)
    (h1 : (J r).symm ⟨y, hy⟩ = (J r').symm ⟨y', hy'⟩) : y = y' := by
  subst h
  exact congrArg Subtype.val ((J r).symm.injective h1)

theorem roy_t2 (J : ∀ r : PosReal, PosReal ≃ {y : InjSeq // r ∈ range y.1}) : T2Space (Roy J) := by
  refine CodedSpace.t2Space (fun i i' j j' h1 h2 => ?_) fun i => i.2
  have h3 : i = i' := roy_code h1 _ _ h2
  subst h3
  exact ⟨rfl, i.2 h1⟩

theorem roy_limit (J : ∀ r : PosReal, PosReal ≃ {y : InjSeq // r ∈ range y.1}) :
    LimitProperty (CodedSpace.first : (ℕ → PosReal × Bool) → Roy J) CodedSpace.W := by
  refine CodedSpace.limitProperty ?_
  intro R G hR hRi hG
  have := hR.to_subtype
  have := hRi.to_subtype
  obtain ⟨g⟩ := nonempty_equiv_of_countable (α := ℕ) (β := R)
  -- the sequences that begin with `v` and continue with an enumeration of `R`
  have hinj : ∀ v ∉ R, Function.Injective (cons v (fun n => (g n).1)) := by
    intro v hv m n h
    cases m with
    | zero => cases n with
      | zero => rfl
      | succ n => exact absurd (show v ∈ R from (show v = (g n).1 from h) ▸ (g n).2) hv
    | succ m => cases n with
      | zero => exact absurd (show v ∈ R from (show (g m).1 = v from h) ▸ (g m).2) hv
      | succ n => rw [g.injective (Subtype.ext (show (g m).1 = (g n).1 from h))]
  have hbad : (R ∪ (fun p : PosReal × PosReal => (J p.1 p.2).1.1 0) '' (R ×ˢ G)).Countable :=
    hR.union ((hR.prod hG).image _)
  obtain ⟨v, hv⟩ : ∃ v, v ∉ R ∪ (fun p : PosReal × PosReal => (J p.1 p.2).1.1 0) '' (R ×ˢ G) := by
    by_contra h
    push Not at h
    exact not_countable (α := PosReal) (countable_univ_iff.1 (hbad.mono fun x _ => h x))
  have hvR : v ∉ R := fun h => hv (Or.inl h)
  refine ⟨⟨_, hinj v hvR⟩, fun b hb => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, (g n).1 = b := ⟨g.symm ⟨b, hb⟩, by rw [Equiv.apply_symm_apply]⟩
  refine ⟨n + 1, rfl, fun h => hv (Or.inr ⟨((g n).1, _), ⟨(g n).2, h⟩, ?_⟩)⟩
  show ((J (g n).1) ((J (g n).1).symm ⟨⟨_, hinj v hvR⟩, n + 1, rfl⟩)).1.1 0 = v
  rw [Equiv.apply_symm_apply]
  rfl

theorem roy_no_selection (J : ∀ r : PosReal, PosReal ≃ {y : InjSeq // r ∈ range y.1})
    {O : Set (Roy J)} (hO : IsOpen O) (hne : O.Nonempty) {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {g : O → Z} (hg : Continuous g) (hgi : Function.Injective g) : ¬ HasSelection (finiteFamily Z 2) := by
  have := uncountable_letters (B := PosReal)
  have : Nonempty PosReal := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  obtain ⟨x, hx⟩ := CodedSpace.exists_first_mem hO hne
  exact no_selection (roy_limit J) CodedSpace.first_injective CodedSpace.first_app_mem
    CodedSpace.W_append CodedSpace.exists_W_subset hO hx hg hgi

/-- There are such bijections. -/
theorem exists_bijections : Nonempty (∀ r : PosReal, PosReal ≃ {y : InjSeq // r ∈ range y.1}) := by
  refine ⟨fun r => Classical.choice (Cardinal.eq.1 (le_antisymm ?_ ?_))⟩
  · have hpos : ∀ (s : PosReal) (n : ℕ), (0 : ℝ) < r.1 + n * s.1 := fun s n =>
      add_pos_of_pos_of_nonneg r.2 (mul_nonneg (Nat.cast_nonneg n) (le_of_lt s.2))
    have hinj : ∀ s : PosReal, Function.Injective fun n : ℕ => (⟨r.1 + n * s.1, hpos s n⟩ : PosReal) := by
      intro s m n h
      have h1 : r.1 + m * s.1 = r.1 + n * s.1 := congrArg Subtype.val h
      have h2 : (m : ℝ) = n := mul_right_cancel₀ (ne_of_gt s.2) (add_left_cancel h1)
      exact_mod_cast h2
    refine Cardinal.mk_le_of_injective (f := fun s : PosReal => (⟨⟨_, hinj s⟩, 0, ?_⟩ : {y : InjSeq // r ∈ range y.1})) ?_
    · exact Subtype.ext (by simp)
    · intro s s' h
      have h1 := congrFun (congrArg (fun y : {y : InjSeq // r ∈ range y.1} => y.1.1) h) 1
      have h2 : r.1 + ((1 : ℕ) : ℝ) * s.1 = r.1 + ((1 : ℕ) : ℝ) * s'.1 := congrArg Subtype.val h1
      have h3 : s.1 = s'.1 := by simpa using h2
      exact Subtype.ext h3
  · calc Cardinal.mk {y : InjSeq // r ∈ range y.1} ≤ Cardinal.mk InjSeq := Cardinal.mk_subtype_le _
      _ ≤ Cardinal.mk (ℕ → PosReal) := Cardinal.mk_subtype_le _
      _ = Cardinal.mk PosReal := by
        rw [← Cardinal.power_def, Cardinal.mk_Ioi_real, Cardinal.mk_nat, Cardinal.continuum_power_aleph0]

/-! ### Kulesza's space -/

namespace Kulesza

theorem exists_ordinary {O : Set kulesza} (hO : IsOpen O) (hne : O.Nonempty) : ∃ x, pt rich_kulesza x ∈ O := by
  classical
  obtain ⟨⟨y, hy⟩, hyO⟩ := hne
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.1 hO
  obtain ⟨h1, h2 | ⟨k, hk, h2, h3, h4, h5⟩⟩ := id hy
  · exact ⟨fun n => ⟨y n, h1 n, h2 n⟩, hyO⟩
  · have hc : Continuous fun β : Ordinal.{0} => Function.update y k β := continuous_const.update k continuous_id
    have h6 : (fun β : Ordinal.{0} => Function.update y k β) ⁻¹' O' ∈ 𝓝 (y k) := by
      refine (hO'.preimage hc).mem_nhds ?_
      show Function.update y k (y k) ∈ O'
      rw [Function.update_eq_self]
      exact hyO
    obtain ⟨l, h7, h8⟩ := exists_Ioc_subset_of_mem_nhds h6 ⟨0, (isSuccLimit_iff.1 h3).1.bot_lt⟩
    have h9 : succ l < y k := h3.succ_lt h7
    have h10 : ∀ n, Function.update y k (succ l) n < ω₁ ∧ ¬ IsSuccLimit (Function.update y k (succ l) n) := by
      intro n
      rcases eq_or_ne n k with rfl | hn
      · rw [Function.update_self]
        exact ⟨h9.trans (h1 _), not_isSuccLimit_succ _⟩
      · rw [Function.update_of_ne hn]
        refine ⟨h1 n, ?_⟩
        rcases lt_or_gt_of_ne hn with h | h
        · exact h2 n h
        · rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h) with rfl | h
          · rw [h4]
            exact not_limit_add hk
          · rcases h5 n h with ⟨α, -, h11⟩ | ⟨-, h11⟩
            · rw [h11]
              exact not_limit_add hk
            · exact fun h12 => absurd (omega0_le_of_isSuccLimit h12) (not_le.2 h11)
    refine ⟨fun n => ⟨_, h10 n⟩, ?_⟩
    exact h8 ⟨lt_succ l, h9.le⟩

theorem no_selection {O : Set kulesza} (hO : IsOpen O) (hne : O.Nonempty) {Z : Type*} [TopologicalSpace Z]
    [T2Space Z] {g : O → Z} (hg : Continuous g) (hgi : Function.Injective g) : ¬ HasSelection (finiteFamily Z 2) := by
  obtain ⟨x, hx⟩ := exists_ordinary hO hne
  exact ClassicalSpaces.no_selection (limitProperty rich_kulesza) (pt_injective _) (pt_app_mem _) W_append
    (exists_W_subset _) hO hx hg hgi

end Kulesza

/-! ### The main theorem -/

/-- Let `O` be a nonempty open subset of the space of Kulesza, Ostaszewski or Roy, and let `g` be a continuous
injective map from `O` to a Hausdorff space `Z`. Then the family of the subsets of `Z` with one or two points
has no continuous selection. -/
theorem main_theorem (Z : Type*) [TopologicalSpace Z] [T2Space Z] :
    (∀ O : Set kulesza, IsOpen O → O.Nonempty → ∀ g : O → Z, Continuous g → Function.Injective g →
      ¬ HasSelection (finiteFamily Z 2)) ∧
    (∀ e, IsEnumeration e → ∀ O : Set (Ostaszewski e), IsOpen O → O.Nonempty → ∀ g : O → Z, Continuous g →
      Function.Injective g → ¬ HasSelection (finiteFamily Z 2)) ∧
    (∀ J, ∀ O : Set (Roy J), IsOpen O → O.Nonempty → ∀ g : O → Z, Continuous g → Function.Injective g →
      ¬ HasSelection (finiteFamily Z 2)) :=
  ⟨fun _ h h' _ hg hi => Kulesza.no_selection h h' hg hi,
    fun _ he _ h h' _ hg hi => ostaszewski_no_selection he h h' hg hi,
    fun J _ h h' _ hg hi => roy_no_selection J h h' hg hi⟩

/-- No nonempty open subspace `O` of the three spaces has a continuous selection for its subsets with one or
two points. -/
theorem no_weak_selection :
    (∀ O : Set kulesza, IsOpen O → O.Nonempty → ¬ HasSelection (finiteFamily O 2)) ∧
    (∀ e, IsEnumeration e → ∀ O : Set (Ostaszewski e), IsOpen O → O.Nonempty → ¬ HasSelection (finiteFamily O 2)) ∧
    (∀ J, ∀ O : Set (Roy J), IsOpen O → O.Nonempty → ¬ HasSelection (finiteFamily O 2)) := by
  refine ⟨fun O h h' => (main_theorem O).1 O h h' id continuous_id Function.injective_id, fun e he O h h' => ?_,
    fun J O h h' => ?_⟩
  · have := ostaszewski_t2 he
    exact (main_theorem O).2.1 e he O h h' id continuous_id Function.injective_id
  · have := roy_t2 J
    exact (main_theorem O).2.2 J O h h' id continuous_id Function.injective_id

/-- So none of the three spaces is an example for Question 15 of Gutev and Nogura: there is no continuous
selection for the nonempty closed subsets. -/
theorem no_closed_selection :
    ¬ HasSelection (closedFamily kulesza) ∧
    (∀ e, IsEnumeration e → ¬ HasSelection (closedFamily (Ostaszewski e))) ∧
    (∀ J, ¬ HasSelection (closedFamily (Roy J))) := by
  refine ⟨fun h => ?_, fun e he h => ?_, fun J h => ?_⟩
  · have x : ℕ → Kulesza.Letter := fun _ => ⟨0, omega_pos 1, Ordinal.not_isSuccLimit_zero⟩
    exact (main_theorem kulesza).1 univ isOpen_univ ⟨Kulesza.pt Kulesza.rich_kulesza x, trivial⟩ Subtype.val
      continuous_subtype_val Subtype.val_injective (hasSelection_two_of_closed h)
  · have := ostaszewski_t2 he
    exact (main_theorem (Ostaszewski e)).2.1 e he univ isOpen_univ
      ⟨CodedSpace.first fun _ => (⟨0, omega_pos 1⟩, true), trivial⟩ Subtype.val
      continuous_subtype_val Subtype.val_injective (hasSelection_two_of_closed h)
  · have := roy_t2 J
    exact (main_theorem (Roy J)).2.2 J univ isOpen_univ
      ⟨CodedSpace.first fun _ => (⟨1, Set.mem_Ioi.2 one_pos⟩, true), trivial⟩ Subtype.val
      continuous_subtype_val Subtype.val_injective (hasSelection_two_of_closed h)

end ClassicalSpaces

#print axioms ClassicalSpaces.main_theorem
#print axioms ClassicalSpaces.no_weak_selection
#print axioms ClassicalSpaces.no_closed_selection
#print axioms ClassicalSpaces.exists_enumeration
#print axioms ClassicalSpaces.exists_bijections

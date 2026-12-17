module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Countable
public import Mathlib.Logic.Encodable.Basic

/-!
# Explicit coding of finite lists and countable dependent sums

The list enumeration below is actual data. Its inverse law and surjectivity
are proved, rather than supplied as an enumeration hypothesis. Recursors are
written explicitly so the compiled owned declaration closure contains no
unsafe recursive backend helpers.

Native `Countable` means that an injective natural-number encoding exists.
Only injections are used here; a general inverse of a surjection is not used.
For dependent sums, the family of fibre encodings is supplied as actual data.
Selecting such a family from pointwise existence is a separate choice issue.
-/

@[expose] public section

namespace Lee.Constructive.CountableCoding

universe u v

/-- Triangular numbers, built by explicit natural-number recursion. -/
def triangular : Nat → Nat := Nat.rec 0 (fun n previous => previous + n + 1)

@[simp] theorem triangular_zero : triangular 0 = 0 := rfl

@[simp] theorem triangular_succ (n : Nat) :
    triangular (n + 1) = triangular n + n + 1 := rfl

/-- The next point in the diagonal traversal of the natural-number plane. -/
def nextPair (p : Nat × Nat) : Nat × Nat :=
  Nat.casesOn p.1 (p.2 + 1, 0) (fun a => (a, p.2 + 1))

/-- A diagonal decoder; all recursion is the native primitive `Nat.rec`. -/
def unpair : Nat → Nat × Nat := Nat.rec (0, 0) (fun _ p => nextPair p)

@[simp] theorem unpair_zero : unpair 0 = (0, 0) := rfl

@[simp] theorem unpair_succ (n : Nat) : unpair (n + 1) = nextPair (unpair n) := rfl

/-- The explicit index of a natural pair in the diagonal traversal. -/
def pair (a b : Nat) : Nat := triangular (a + b) + b

theorem unpair_diagonal (n : Nat) :
    ∀ b : Nat, b ≤ n → unpair (triangular n + b) = (n - b, b) := by
  induction n with
  | zero =>
    intro b hb
    cases Nat.eq_zero_of_le_zero hb
    rfl
  | succ n ih =>
    have hbase : unpair (triangular (n + 1)) = (n + 1, 0) := by
      rw [triangular_succ, unpair_succ, ih n (Nat.le_refl n), Nat.sub_self]
      rfl
    intro b
    induction b with
    | zero =>
      intro _
      simpa only [Nat.add_zero, Nat.sub_zero] using hbase
    | succ b ihb =>
      intro hb
      have hbn : b ≤ n := Nat.le_of_succ_le_succ hb
      have hbn' : b ≤ n + 1 := Nat.le_succ_of_le hbn
      rw [Nat.add_succ, unpair_succ, ihb hbn', Nat.succ_sub hbn]
      change (n - b, b + 1) = (n + 1 - (b + 1), b + 1)
      rw [Nat.succ_sub_succ]

@[simp] theorem unpair_pair (a b : Nat) : unpair (pair a b) = (a, b) := by
  unfold pair
  simpa only [Nat.add_sub_cancel] using
    unpair_diagonal (a + b) b (Nat.le_add_left b a)

theorem pair_nextPair (p : Nat × Nat) :
    pair (nextPair p).1 (nextPair p).2 = pair p.1 p.2 + 1 := by
  rcases p with ⟨a, b⟩
  cases a with
  | zero =>
    change pair (b + 1) 0 = pair 0 b + 1
    simp only [pair, Nat.zero_add, Nat.add_zero, triangular_succ]
  | succ a =>
    change pair a (b + 1) = pair (a + 1) b + 1
    simp only [pair, Nat.succ_add, Nat.add_succ]

@[simp] theorem pair_unpair (n : Nat) : pair (unpair n).1 (unpair n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [unpair_succ, pair_nextPair, ih]

theorem pair_eq_pair {a b c d : Nat} : pair a b = pair c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    have hp := congrArg unpair h
    rw [unpair_pair, unpair_pair] at hp
    exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
  · rintro ⟨ha, hb⟩
    cases ha
    cases hb
    rfl

theorem right_le_pair (a b : Nat) : b ≤ pair a b :=
  Nat.le_add_left b (triangular (a + b))

theorem unpair_right_le (n : Nat) : (unpair n).2 ≤ n := by
  simpa only [pair_unpair] using right_le_pair (unpair n).1 (unpair n).2

/-- The explicit diagonal pairing is an actual equivalence. -/
def pairEquiv : Nat × Nat ≃ Nat where
  toFun p := pair p.1 p.2
  invFun := unpair
  left_inv p := by cases p; exact unpair_pair _ _
  right_inv := pair_unpair

/-- A natural list is encoded by zero or a successor of a paired head and tail. -/
def encodeNatList : List Nat → Nat :=
  List.rec 0 (fun a _ n => Nat.succ (pair a n))

@[simp] theorem encodeNatList_nil : encodeNatList [] = 0 := rfl

@[simp] theorem encodeNatList_cons (a : Nat) (xs : List Nat) :
    encodeNatList (a :: xs) = Nat.succ (pair a (encodeNatList xs)) := rfl

/-- A decoder with explicit finite fuel. No well-founded choice is hidden in it. -/
def decodeNatListFuel (fuel : Nat) : Nat → List Nat :=
  Nat.rec (fun _ => [])
    (fun _ previous n =>
      match n with
      | 0 => []
      | Nat.succ k => (unpair k).1 :: previous (unpair k).2)
    fuel

@[simp] theorem decodeNatListFuel_zero (n : Nat) : decodeNatListFuel 0 n = [] := rfl

@[simp] theorem decodeNatListFuel_succ_zero (fuel : Nat) :
    decodeNatListFuel (fuel + 1) 0 = [] := rfl

@[simp] theorem decodeNatListFuel_succ_succ (fuel n : Nat) :
    decodeNatListFuel (fuel + 1) (n + 1) =
      (unpair n).1 :: decodeNatListFuel fuel (unpair n).2 := rfl

theorem length_le_encodeNatList (xs : List Nat) : xs.length ≤ encodeNatList xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons a xs ih =>
    exact Nat.succ_le_succ (ih.trans (right_le_pair a (encodeNatList xs)))

theorem decodeNatListFuel_encodeNatList (xs : List Nat) (fuel : Nat)
    (h : xs.length ≤ fuel) : decodeNatListFuel fuel (encodeNatList xs) = xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons a xs ih =>
    cases fuel with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ fuel =>
      have ht : xs.length ≤ fuel := Nat.succ_le_succ_iff.mp h
      simpa only [encodeNatList_cons, decodeNatListFuel_succ_succ, unpair_pair] using
        congrArg (List.cons a) (ih fuel ht)

/-- A total enumeration: the encoded number itself supplies sufficient fuel. -/
def decodeNatList (n : Nat) : List Nat := decodeNatListFuel n n

theorem decodeNatList_encodeNatList (xs : List Nat) :
    decodeNatList (encodeNatList xs) = xs :=
  decodeNatListFuel_encodeNatList xs (encodeNatList xs) (length_le_encodeNatList xs)

theorem encodeNatList_decodeNatListFuel (fuel n : Nat) (h : n ≤ fuel) :
    encodeNatList (decodeNatListFuel fuel n) = n := by
  induction fuel generalizing n with
  | zero =>
    cases Nat.eq_zero_of_le_zero h
    rfl
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [decodeNatListFuel_succ_succ, encodeNatList_cons]
      have ht : (unpair n).2 ≤ fuel :=
        (unpair_right_le n).trans (Nat.le_of_succ_le_succ h)
      rw [ih _ ht, pair_unpair]

theorem encodeNatList_decodeNatList (n : Nat) :
    encodeNatList (decodeNatList n) = n :=
  encodeNatList_decodeNatListFuel n n (Nat.le_refl n)

/-- Finite natural-number lists and natural numbers are explicitly equivalent. -/
def natListEquiv : List Nat ≃ Nat where
  toFun := encodeNatList
  invFun := decodeNatList
  left_inv := decodeNatList_encodeNatList
  right_inv := encodeNatList_decodeNatList

theorem encodeNatList_injective : Function.Injective encodeNatList := by
  intro xs ys h
  have he := congrArg decodeNatList h
  simpa only [decodeNatList_encodeNatList] using he

theorem decodeNatList_surjective : Function.Surjective decodeNatList :=
  fun xs => ⟨encodeNatList xs, decodeNatList_encodeNatList xs⟩

/-- Explicit coding of the finite lists used to index basic product cylinders. -/
def encodePairList (xs : List (Nat × Nat)) : Nat :=
  encodeNatList (xs.map (fun p => pair p.1 p.2))

/-- Actual enumeration of all finite lists of coordinate/basis-index pairs. -/
def decodePairList (n : Nat) : List (Nat × Nat) :=
  (decodeNatList n).map unpair

theorem decodePairList_encodePairList (xs : List (Nat × Nat)) :
    decodePairList (encodePairList xs) = xs := by
  unfold decodePairList encodePairList
  rw [decodeNatList_encodeNatList]
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rcases p with ⟨a, b⟩
    simpa only [List.map_cons, unpair_pair] using congrArg (List.cons (a, b)) ih

theorem encodePairList_injective : Function.Injective encodePairList := by
  intro xs ys h
  have he := congrArg decodePairList h
  simpa only [decodePairList_encodePairList] using he

theorem decodePairList_surjective : Function.Surjective decodePairList :=
  fun xs => ⟨encodePairList xs, decodePairList_encodePairList xs⟩

theorem encodePairList_decodePairList (n : Nat) :
    encodePairList (decodePairList n) = n := by
  have hmap (xs : List Nat) :
      (xs.map unpair).map (fun p => pair p.1 p.2) = xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simpa only [List.map_cons, pair_unpair] using congrArg (List.cons a) ih
  unfold encodePairList decodePairList
  rw [hmap, encodeNatList_decodeNatList]

/-- The coordinate/basis-index lists also have an actual natural-number equivalence. -/
def pairListEquiv : List (Nat × Nat) ≃ Nat where
  toFun := encodePairList
  invFun := decodePairList
  left_inv := decodePairList_encodePairList
  right_inv := encodePairList_decodePairList

/-- The native constructive encoding interface, instantiated by actual identity data. -/
@[instance_reducible] def natEncodable : Encodable Nat where
  encode := fun n => n
  decode := some
  encodek := fun _ => rfl

/-- Finite indices are decoded by the decidable natural-number bound. -/
@[instance_reducible] def finEncodable (n : Nat) : Encodable (Fin n) where
  encode := Fin.val
  decode k := if h : k < n then some ⟨k, h⟩ else none
  encodek i := by simp only [dif_pos i.isLt]

/-- Our natural-list enumeration supplies an actual native encoding instance. -/
@[instance_reducible] def natListEncodable : Encodable (List Nat) where
  encode := encodeNatList
  decode n := some (decodeNatList n)
  encodek xs := congrArg some (decodeNatList_encodeNatList xs)

/-- Our pair-list enumeration likewise supplies an actual native encoding instance. -/
@[instance_reducible] def pairListEncodable : Encodable (List (Nat × Nat)) where
  encode := encodePairList
  decode n := some (decodePairList n)
  encodek xs := congrArg some (decodePairList_encodePairList xs)

/-- Transport a supplied native encoding along an actual equivalence. -/
@[instance_reducible] def equivEncodable {A : Type u} {B : Type v}
    (e : A ≃ B) (d : Encodable B) : Encodable A where
  encode a := d.encode (e a)
  decode n := (d.decode n).map e.symm
  encodek a := by
    rw [d.encodek]
    exact congrArg some (e.symm_apply_apply a)

/-- A supplied family of decoders gives a native dependent-sum decoder. -/
@[instance_reducible] def sigmaEncodable {I : Type u} {A : I → Type v}
    (e : Encodable I) (f : (i : I) → Encodable (A i)) : Encodable (Sigma A) where
  encode x := pair (e.encode x.1) ((f x.1).encode x.2)
  decode n := (e.decode (unpair n).1).bind fun i =>
    ((f i).decode (unpair n).2).map (Sigma.mk i)
  encodek x := by
    rcases x with ⟨i, a⟩
    rw [unpair_pair, e.encodek]
    change ((f i).decode ((f i).encode a)).map (Sigma.mk i) = some ⟨i, a⟩
    rw [(f i).encodek]
    rfl

/-- Decode a finite word using the supplied alphabet decoder. -/
def decodeWord {A : Type u} (e : Encodable A) : List Nat → Option (List A) :=
  List.rec (some [])
    (fun n _ tail => (e.decode n).bind fun a => tail.map (List.cons a))

theorem decodeWord_encode {A : Type u} (e : Encodable A) (xs : List A) :
    decodeWord e (xs.map e.encode) = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (e.decode (e.encode a)).bind
      (fun a' => (decodeWord e (xs.map e.encode)).map (List.cons a')) = some (a :: xs)
    rw [e.encodek, ih]
    rfl

/-- Finite words over any supplied native encoding have a native encoding. -/
@[instance_reducible] def listEncodable {A : Type u} (e : Encodable A) :
    Encodable (List A) where
  encode xs := encodeNatList (xs.map e.encode)
  decode n := decodeWord e (decodeNatList n)
  encodek xs := by
    rw [decodeNatList_encodeNatList]
    exact decodeWord_encode e xs

/-- Two supplied encodings give an encoding of their product. -/
def productEmbedding {A : Type u} {B : Type v} (e : A ↪ Nat) (f : B ↪ Nat) :
    A × B ↪ Nat where
  toFun p := pair (e p.1) (f p.2)
  inj' := by
    intro p q h
    obtain ⟨ha, hb⟩ := pair_eq_pair.mp h
    exact Prod.ext (e.injective ha) (f.injective hb)

/-- A supplied family of fibre encodings gives a dependent-sum encoding. -/
def sigmaEmbedding {I : Type u} {A : I → Type v} (e : I ↪ Nat)
    (f : (i : I) → A i ↪ Nat) : Sigma A ↪ Nat where
  toFun x := pair (e x.1) (f x.1 x.2)
  inj' := by
    intro x y h
    rcases x with ⟨i, a⟩
    rcases y with ⟨j, b⟩
    obtain ⟨hi, hab⟩ := pair_eq_pair.mp h
    have hij := e.injective hi
    cases hij
    exact congrArg (Sigma.mk i) ((f i).injective hab)

/-- Finite words over an explicitly encoded alphabet have an explicit encoding. -/
def listEmbedding {A : Type u} (e : A ↪ Nat) : List A ↪ Nat where
  toFun xs := encodeNatList (xs.map e)
  inj' := by
    intro xs ys h
    exact (List.map_inj_right e.injective).mp (encodeNatList_injective h)

/-- Restriction of an actual encoding does not require deciding the predicate. -/
def subtypeEmbedding {A : Type u} (e : A ↪ Nat) (P : A → Prop) : {a // P a} ↪ Nat where
  toFun a := e a.val
  inj' := fun _ _ h => Subtype.ext (e.injective h)

/-- The native injective form of countability is inherited by arbitrary subtypes. -/
theorem countable_subtype {A : Type u} [Countable A] (P : A → Prop) :
    Countable {a // P a} := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat A
  let f := subtypeEmbedding ⟨e, he⟩ P
  exact ⟨⟨f, f.injective⟩⟩

/-- Two existential encodings can be assembled inside a proposition. -/
theorem countable_product {A : Type u} {B : Type v} [Countable A] [Countable B] :
    Countable (A × B) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat A
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat B
  let g := productEmbedding ⟨e, he⟩ ⟨f, hf⟩
  exact ⟨⟨g, g.injective⟩⟩

/-- This theorem takes the fibre encodings as data and makes no selection of them. -/
theorem countable_sigma_of_encodings {I : Type u} {A : I → Type v}
    (e : I ↪ Nat) (f : (i : I) → A i ↪ Nat) : Countable (Sigma A) :=
  ⟨⟨sigmaEmbedding e f, (sigmaEmbedding e f).injective⟩⟩

/-- Native countability of an alphabet implies native countability of finite words. -/
theorem countable_list {A : Type u} [Countable A] : Countable (List A) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat A
  let f := listEmbedding ⟨e, he⟩
  exact ⟨⟨f, f.injective⟩⟩

end Lee.Constructive.CountableCoding

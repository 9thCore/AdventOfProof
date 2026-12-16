/--
Show that alternating sums of sublists over all sublists
only depend on L[0] for a list L
-/

-- Constructing all sublists
def subs {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subs xs ++ (subs xs).map (x :: ·)

-- Alternating sums over lists
def altSum : List Int → Int
  | [] => 0
  | x :: xs => x - altSum xs

-- Lemma from mathlib
theorem add_add_add_comm (a b c d : Int) : a + b + (c + d) = a + c + (b + d) := by
  simp only [Int.add_left_comm, Int.add_assoc]

-- len(subsets) = 2^|xs|
theorem subs_length {α : Type} (xs : List α) :
    (subs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [subs]
    rw [List.length_append, List.length_map]
    rw [ih]
    rw [List.length_cons]
    rw [Nat.pow_succ, Nat.mul_two]

-- Challenges
theorem subAsAdd (x y : Int) : x - y = x + (-y) := by rfl

theorem addOneMul (x y : Int) : x + x * y = x * (y + 1) := by
  rw [Int.mul_add, Int.mul_one, Int.add_comm]

theorem subDist (x y : Int) : -(x + y) = -x - y := by
  rw [← Int.mul_neg_one, ← Int.mul_neg_one x, subAsAdd, ← Int.mul_neg_one y]
  rw [Int.add_mul]

theorem intermediary (x : Int) (tail : List (List Int))
    : (List.map altSum (List.map (fun x_1 => x :: x_1) tail)).sum = x * tail.length - (List.map altSum tail).sum := by
  induction tail with | nil | cons head tail h
  rw [List.map, List.map, List.sum_nil, List.length]
  simp

  simp
  simp at h
  rw [h, altSum]
  repeat rw [subAsAdd]
  rw [add_add_add_comm, addOneMul, subDist, ← subAsAdd]

theorem addAddSubCancel (x y : Int) : x + y - x = y := by
  rw [Int.add_comm x y, Int.add_sub_cancel]

-- The sum of alternating sums of x ∷ xs only depends on x
theorem altSum_subs (x : Int) (xs : List Int) :
    ((subs (x :: xs)).map altSum).sum = x * 2 ^ xs.length := by
  rw [subs, List.map_append, List.sum_append]
  rw [intermediary, subs_length, ← Int.add_sub_assoc, addAddSubCancel]
  rfl

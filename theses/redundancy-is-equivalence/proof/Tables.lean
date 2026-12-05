import Loops

/-! # Tables as functions, and matches under a precondition

    `exact/tables.py` replaces a read `T[e]` of a constant table by
    `f(e)`, where `f` is a unit's value that reproduces the table.
    It checks `T i = f i` at every index below the table's length and
    replaces only reads whose index the range analysis puts below that
    length.

    1. `checkall`: a check of every index (the list all of `range n`)
       gives the equation at every index below `n`. Visiting every index
       is a proof, not a sample.
    2. `tableread`: so a read whose index is below `n` equals `f` of
       that index, for every input. No other step uses the table.
    3. `condcongr`: a conditional loop match (64-bit inputs below
       2^63) is `stepcongr` from `Loops` with `D` the precondition.
       `exact/loops.py` checks that each restricted state variable stays
       below 2^63 after a step (`closed`) and proves each component on
       inputs masked to the precondition (`comm` on `D`).

    Only core Lean is used. -/


namespace Tables

theorem checkall (T f : Nat → Nat) :
    ∀ n, (List.range n).all (fun i => T i == f i) = true → ∀ i, i < n → T i = f i := by
  intro n h i hi
  have hm : i ∈ List.range n := List.mem_range.mpr hi
  have := List.all_eq_true.mp h i hm
  exact beq_iff_eq.mp this

theorem tableread (T f : Nat → Nat) (n : Nat)
    (h : (List.range n).all (fun i => T i == f i) = true)
    (e : Nat) (he : e < n) : T e = f e :=
  checkall T f n h e he

theorem condcongr {S U : Type} (f : S → S) (g : U → U) (e : S → U)
    (pre : S → Prop) (closed : ∀ s, pre s → pre (f s))
    (comm : ∀ s, pre s → g (e s) = e (f s)) :
    ∀ n s, pre s → Loops.iter g n (e s) = e (Loops.iter f n s) :=
  Loops.stepcongr f g e pre closed comm

/-- A run match on the iterations a loop actually makes: the invariant
    `D` (counter ranges) need only be kept, and the bodies need only
    commute, on states where the guard holds; the guards agree on `D`. -/
theorem guardcongr {S T : Type} (f : S → S) (g : T → T) (e : S → T)
    (c : S → Bool) (d : T → Bool) (D : S → Prop)
    (closed : ∀ s, D s → c s = true → D (f s))
    (comm : ∀ s, D s → c s = true → g (e s) = e (f s))
    (guard : ∀ s, D s → d (e s) = c s) :
    ∀ n s, D s → Loops.runw g d n (e s) = e (Loops.runw f c n s) := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    show (if d (e s) then Loops.runw g d n (g (e s)) else e s)
       = e (if c s then Loops.runw f c n (f s) else s)
    rw [guard s hs]
    cases h : c s with
    | false => rfl
    | true =>
      show Loops.runw g d n (g (e s)) = e (Loops.runw f c n (f s))
      rw [comm s hs h]
      exact ih (f s) (closed s hs h)

#print axioms checkall
#print axioms tableread
#print axioms condcongr
#print axioms guardcongr

end Tables

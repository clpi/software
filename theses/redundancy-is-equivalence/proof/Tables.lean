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

#print axioms checkall
#print axioms tableread
#print axioms condcongr

end Tables

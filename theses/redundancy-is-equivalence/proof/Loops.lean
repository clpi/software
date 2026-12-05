/-! # Whole loops on the one graph

    `exact/loops.py` joins two loops, in any two languages, when a map
    from the first loop's state to the second's commutes with their
    bodies on a set of states the first body keeps, and, for a whole
    loop, carries the first guard to the second. The map is the renaming
    of the match followed by the domain masks; it may forget state (a
    projection onto a closed set of variables). These theorems are why
    that is enough, with no bound on the number of iterations.

    1. `stepcongr`: bodies that commute through the map agree after any
       common number of iterations.
    2. `runcongr`: if the guards also agree through the map, the two
       loops, each run while its guard holds with any common fuel, end in
       states that agree through the map.
    3. `projcongr`: the same for a projection: if the matched part of
       each state evolves on its own, a match of those parts is a match
       of the loops on them.

    Only core Lean is used. -/

namespace Loops

/-- Run a body `n` times. -/
def iter {S : Type} (f : S → S) : Nat → S → S
  | 0, s => s
  | n + 1, s => iter f n (f s)

/-- Run a body while the guard holds, with fuel `n`. -/
def runw {S : Type} (f : S → S) (c : S → Bool) : Nat → S → S
  | 0, s => s
  | n + 1, s => if c s then runw f c n (f s) else s

theorem stepcongr {S T : Type} (f : S → S) (g : T → T) (e : S → T)
    (D : S → Prop) (closed : ∀ s, D s → D (f s))
    (comm : ∀ s, D s → g (e s) = e (f s)) :
    ∀ n s, D s → iter g n (e s) = e (iter f n s) := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    show iter g n (g (e s)) = e (iter f n (f s))
    rw [comm s hs]
    exact ih (f s) (closed s hs)

theorem runcongr {S T : Type} (f : S → S) (g : T → T) (e : S → T)
    (c : S → Bool) (d : T → Bool)
    (D : S → Prop) (closed : ∀ s, D s → D (f s))
    (comm : ∀ s, D s → g (e s) = e (f s))
    (guard : ∀ s, D s → d (e s) = c s) :
    ∀ n s, D s → runw g d n (e s) = e (runw f c n s) := by
  intro n
  induction n with
  | zero => intro s _; rfl
  | succ n ih =>
    intro s hs
    show (if d (e s) then runw g d n (g (e s)) else e s)
       = e (if c s then runw f c n (f s) else s)
    rw [guard s hs]
    cases c s with
    | false => rfl
    | true =>
      show runw g d n (g (e s)) = e (runw f c n (f s))
      rw [comm s hs]
      exact ih (f s) (closed s hs)

/-- A projection whose image evolves on its own: the matched variables'
    next values read only matched variables. -/
theorem projcongr {S P : Type} (f : S → S) (p : S → P) (F : P → P)
    (own : ∀ s, p (f s) = F (p s)) :
    ∀ n s, p (iter f n s) = iter F n (p s) := by
  intro n
  induction n with
  | zero => intro s; rfl
  | succ n ih =>
    intro s
    show p (iter f n (f s)) = iter F n (F (p s))
    rw [ih (f s), own s]

/-- Two loops whose matched parts evolve on their own and match through
    `e` agree on those parts after any common number of iterations. -/
theorem matchcongr {S T P Q : Type} (f : S → S) (g : T → T)
    (p : S → P) (q : T → Q) (F : P → P) (G : Q → Q) (e : P → Q)
    (D : P → Prop) (closed : ∀ x, D x → D (F x))
    (ownf : ∀ s, p (f s) = F (p s)) (owng : ∀ t, q (g t) = G (q t))
    (comm : ∀ x, D x → G (e x) = e (F x)) :
    ∀ n s t, D (p s) → q t = e (p s) → q (iter g n t) = e (p (iter f n s)) := by
  intro n s t hs ht
  rw [projcongr g q G owng n t, projcongr f p F ownf n s, ht]
  exact stepcongr F G e D closed comm n (p s) hs

#print axioms stepcongr
#print axioms runcongr
#print axioms projcongr
#print axioms matchcongr

end Loops

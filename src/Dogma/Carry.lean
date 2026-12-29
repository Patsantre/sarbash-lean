import Dogma.MultipleLoans



set_option autoImplicit false
namespace Dogma.Destination

def Credit (p : Payment) (v : Selection) (a : Cause) (xs : List Share) (q : Nat) :=
  ∃ ys, v = .target a ys ∧ Proper (min p.units (principal ys)) ys xs ∧
    q + spent xs = p.units

def Pending (p : Payment) (v : Selection) (why : Problem) :=
  v = .stop why ∨ ∃ a ys, v = .target a ys ∧
    (¬∃ xs, Proper (min p.units (principal ys)) ys xs) ∧
    why = (if principal ys == 0 then .badGroup else .fraction)

theorem pending_iff (p : Payment) (v : Selection) (why : Problem) :
    settle p v = .pending why p.units ↔ Pending p v why := by
  cases v with
  | stop h => simp [Pending,settle]
  | target a ys =>
    simp only [settle,Pending,← divide_iff]
    cases g : divide (min p.units (principal ys)) ys with
    | none =>
      constructor
      · intro h
        refine Or.inr ⟨a,ys,rfl,?_,(Batch.pending.inj h).1.symm⟩
        simp [g]
      · rintro (h|⟨_,_,eq,_,rfl⟩)
        · cases h
        · cases eq; rfl
    | some xs =>
      constructor
      · intro h; cases h
      · rintro (h|⟨_,_,eq,u,_⟩)
        · cases h
        · cases eq; exact False.elim (u ⟨_,g⟩)

inductive PathOf (r : Rule) (d : Departures) :
    Nat → Payment → List Entry → Selection → Result → Prop
  | zero (p : Payment) (es : List Entry) (v : Selection) :
      PathOf r d 0 p es v ⟨[],[],some .noProgress,p.units⟩
  | halt {n : Nat} {p : Payment} {es : List Entry} {v : Selection} {h : Problem}
      (issue : Pending p v h) : PathOf r d (n+1) p es v ⟨[],[],some h,p.units⟩
  | done {n : Nat} {p : Payment} {es : List Entry} {v : Selection}
      {a : Cause} {xs : List Share} (full : Credit p v a xs 0) :
      PathOf r d (n+1) p es v ⟨xs,[a],none,0⟩
  | held {n : Nat} {p : Payment} {es : List Entry} {v : Selection}
      {a : Cause} {xs : List Share} {q : Nat} (part : Credit p v a xs q)
      (still : 0 < q) (stops : r.recycle = false) :
      PathOf r d (n+1) p es v ⟨xs,[a],some .carry,q⟩
  | next {n : Nat} {p : Payment} {es : List Entry} {v : Selection}
      {a : Cause} {xs : List Share} {q : Nat} {out : Result} (part : Credit p v a xs q)
      (still : 0 < q) (continues : r.recycle = true)
      (rest : PathOf r d n {p with units:=q} (unpaid es xs)
        (nextSelection r {p with units:=q} (unpaid es xs) d) out) :
      PathOf r d (n+1) p es v (prepend a xs out)

theorem path_iff (r : Rule) (d : Departures) (n : Nat) (p : Payment) (es : List Entry)
    (v : Selection) (out : Result) :
    run r d n p es v = out ↔ PathOf r d n p es v out := by
  constructor
  · rintro rfl
    induction n generalizing p es v with
    | zero => exact .zero _ _ _
    | succ n ih =>
      rw [run]
      cases h : settle p v with
      | pending why held =>
        have u : held = p.units := by
          cases v with
          | stop => cases h; rfl
          | target a ys =>
            simp only [settle] at h
            cases x : divide (min p.units (principal ys)) ys <;> rw [x] at h <;> cases h
            rfl
        subst held
        exact .halt ((pending_iff _ _ _).mp h)
      | recorded a xs q =>
        have t := (settle_iff _ _ _ _ _).mp h
        by_cases left : q = 0
        · subst q; exact .done t
        · cases ok : r.recycle
          · simp [left,ok]
            exact .held t (by omega) ok
          · simp [left,ok]
            exact .next t (by omega) ok (ih _ _ _)
  · intro h
    induction h with
    | zero => rfl
    | halt u => rw [run,(pending_iff _ _ _).mpr u]
    | done u => rw [run,(settle_iff _ _ _ _ _).mpr u]; rfl
    | held u k v => rw [run,(settle_iff _ _ _ _ _).mpr u]; simp [Nat.ne_of_gt k,v]
    | next u k v _ ih => rw [run,(settle_iff _ _ _ _ _).mpr u]; simp [Nat.ne_of_gt k,v,ih]

theorem whole_report (r : Rule) (p : Payment) (es : List Entry) (s : Signal)
    (d : Departures) (out : Result) :
    report r p es s d = out ↔
    PathOf r d es.length p es (select r p es s d) out := path_iff _ _ _ _ _ _ _

end Dogma.Destination

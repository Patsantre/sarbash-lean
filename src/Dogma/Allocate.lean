import Dogma.ChoiceProof




set_option autoImplicit false
namespace Dogma.Destination

inductive Batch where
  | recorded (cause : Cause) (rows : List Share) (pending : Nat)
  | pending (why : Problem) (amount : Nat)
  deriving Repr, DecidableEq

def settle (p : Payment) (s : Selection) :=
  match s with
  | .stop h => Batch.pending h p.units
  | .target a es =>
    let n := min p.units (principal es)
    match divide n es with
    | some xs => .recorded a xs (p.units-n)
    | none => .pending (if principal es == 0 then .badGroup else .fraction) p.units

def start (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :=
  settle p (select r p es s d)

def Clearing (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures)
    (a : Cause) (xs : List Share) (q : Nat) :=
  ∃ ys, Chooses r p es s d a ys ∧ Proper (min p.units (principal ys)) ys xs ∧
    q + spent xs = p.units

theorem settle_iff (p : Payment) (v : Selection) (a : Cause) (xs : List Share) (q : Nat) :
    settle p v = .recorded a xs q ↔
      ∃ ys, v = .target a ys ∧ Proper (min p.units (principal ys)) ys xs ∧
        q + spent xs = p.units := by
  cases v with
  | stop g => simp [settle]
  | target b ys =>
    simp only [settle,← divide_iff,Selection.target.injEq]
    cases g : divide (min p.units (principal ys)) ys with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨_,⟨rfl,rfl⟩,h,_⟩; rw [g] at h; cases h
    | some zs =>
      have e := (full_cost _ _ _ g).1
      constructor
      · intro h
        cases h
        exact ⟨_,⟨rfl,rfl⟩,g,by omega⟩
      · rintro ⟨_,⟨rfl,rfl⟩,h,f⟩
        rw [g] at h
        cases h
        rw [show q = p.units - min p.units (principal ys) by omega]

theorem start_iff (r : Rule) (p : Payment) (es : List Entry) (s : Signal)
    (d : Departures) (a : Cause) (xs : List Share) (q : Nat) :
    start r p es s d = .recorded a xs q ↔ Clearing r p es s d a xs q := by
  simp only [start,settle_iff,select_iff,Clearing]

theorem gap_iff (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :
    (∃ z, start r p es s d = .pending z p.units) ↔ ¬∃ a xs q, Clearing r p es s d a xs q := by
  constructor
  · rintro ⟨z,h⟩ ⟨a,xs,q,y⟩
    rw [← start_iff,h] at y; cases y
  · intro h
    have no : ∀ a xs q, start r p es s d ≠ .recorded a xs q :=
      fun a xs q e => h ⟨a,xs,q,(start_iff _ _ _ _ _ _ _ _).mp e⟩
    unfold start settle at *
    cases u : select r p es s d <;> rw [u] at no <;> simp only at *
    · split
      · next a xs eq => rw [eq] at no; exact False.elim (no _ _ _ rfl)
      · exact ⟨_,rfl⟩
    · exact ⟨_,rfl⟩

def unpaid (es : List Entry) (rows : List Share) :=
  es.filter fun e => !rows.any (fun z => z.entry.bond.key == e.bond.key)

theorem unpaid_iff (es : List Entry) (rows : List Share) (e : Entry) :
    e ∈ unpaid es rows ↔ e ∈ es ∧ ∀ z ∈ rows, z.entry.bond.key ≠ e.bond.key := by
  simp only [unpaid,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,List.any_eq_true,
    beq_iff_eq,not_exists,not_and]

structure Result where
  rows : List Share
  reasons : List Cause
  unresolved : Option Problem
  held : Nat
  deriving Repr, DecidableEq

def prepend (a : Cause) (xs : List Share) (out : Result) : Result :=
  {out with rows:=xs ++ out.rows,reasons:=a::out.reasons}

def nextSelection (r : Rule) (p : Payment) (es : List Entry) (d : Departures) :=
  match es with
  | [e] => if r.recheckSole then stage d.second (stage d.third (.target .soleRemainder [e]))
           else .target .soleRemainder [e]
  | _ => fallback r p es d



def run (r : Rule) (d : Departures) : Nat → Payment → List Entry → Selection → Result
  | 0,p,_,_ => ⟨[],[],some .noProgress,p.units⟩
  | n+1,p,es,sel =>
    match settle p sel with
    | .pending h _ => ⟨[],[],some h,p.units⟩
    | .recorded a xs q =>
      if q == 0 then ⟨xs,[a],none,0⟩
      else if !r.recycle then ⟨xs,[a],some .carry,q⟩
      else
        let left := unpaid es xs
        let rest := {p with units:=q}
        prepend a xs (run r d n rest left (nextSelection r rest left d))

def report (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :=
  run r d es.length p es (select r p es s d)

theorem spent_append (xs ys : List Share) : spent (xs++ys) = spent xs + spent ys := by
  induction xs with
  | nil => simp [spent]
  | cons x xs ih => simp [spent,ih,Nat.add_assoc]

theorem run_balance (r : Rule) (d : Departures) (n : Nat) (p : Payment)
    (es : List Entry) (sel : Selection) :
    let out := run r d n p es sel
    spent out.rows + out.held = p.units ∧ ∀ x ∈ out.rows, x.received ≤ x.entry.bond.units := by
  induction n generalizing p es sel with
  | zero => simp [run,spent]
  | succ n ih =>
    simp only [run]
    cases h : settle p sel with
    | pending => simp [spent]
    | recorded a xs q =>
      obtain ⟨ys,_,g,c⟩ := (settle_iff _ _ _ _ _).mp h
      have u := (full_cost _ _ _ ((divide_iff _ _ _).mpr g)).2.2
      dsimp only
      split
      · next z => rw [beq_iff_eq] at z; exact ⟨by dsimp only; omega,u⟩
      · split
        · exact ⟨by dsimp only; omega,u⟩
        · have v := ih {p with units:=q} (unpaid es xs)
            (nextSelection r {p with units:=q} (unpaid es xs) d)
          dsimp only [prepend] at *
          rw [spent_append]
          refine ⟨by omega,fun z hz => ?_⟩
          exact (Joint.append.mp hz).elim (u z) (v.2 z)

theorem conservation (r : Rule) (p : Payment) (es : List Entry) (s : Signal) (d : Departures) :
    let out := report r p es s d
    spent out.rows + out.held = p.units ∧ ∀ x ∈ out.rows, x.received ≤ x.entry.bond.units :=
  run_balance _ _ _ _ _ _

end Dogma.Destination

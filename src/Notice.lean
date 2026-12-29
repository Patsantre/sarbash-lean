import MixBOffset




set_option autoImplicit false
namespace Revision.Notice
open Life Life.Model Mixed

inductive Reading where
  | whole
  | partialAmount
  deriving Repr, DecidableEq

structure File where
  titles : Nat → Option B.Title := fun _ => none
  statements : Nat → Option B.Statement := fun _ => none
  ref : EventId → Option Nat := fun _ => none
  reading : Reading := .whole

inductive Reason where
  | reference | statement | title | receipt | signer | sameDebt | holder | unavailable
  | reciprocal | homogeneous | termsMet | allowed | valid
  | zero | principal | statementLimit | titleLimit | shortfall
  deriving Repr, DecidableEq

inductive Problem where
  | missing (event : EventId) (why : Reason)
  | rejected (event : EventId) (why : Reason)
  deriving Repr, DecidableEq



def File.papers (d : File) : B.Papers :=
  ⟨fun k => (d.titles k).getD ⟨0,0,⟨0,0⟩⟩, fun id => (d.ref id).bind d.statements⟩

def debit (d : File) (key : Nat) (e : Event) : Nat :=
  match e.fact with
  | .offsetApplied _ n => if d.ref e.id = some key then n else 0
  | _ => 0

def spent (d : File) (key : Nat) : List Event → Nat
  | [] => 0
  | e :: es => debit d key e + spent d key es



private def tests (id : EventId) : List (Reason × Option Bool) → Option Problem
  | [] => none
  | (_, some true) :: more => tests id more
  | (why, some false) :: _ => some (.rejected id why)
  | (why, none) :: _ => some (.missing id why)

private def signed (i : Input) (w byWhom : Person) : Bool :=
  match i.rules.offsetBy with
  | .unverified => false
  | .creditor => byWhom == i.raw.terms.creditor
  | .counterparty => byWhom == w



private def assess (i : Input) (d : File) (xs : List Event) (e : Event)
    (w n key : Nat) (s : B.Statement) (t : B.Title) : Option Problem :=
  let moment := Compare.A.atEvent e
  let balance := (Compare.B.totals i.raw.terms xs).left
  let notice := s.declared - spent d key xs
  let title := B.free d.papers s.title xs
  tests e.id [
    (.receipt, s.received.map fun date => !(moment.before date)),
    (.signer, some (signed i w s.byWhom)),
    (.sameDebt, some (s.title != i.raw.terms.debt)),
    (.holder, some (t.holder == w)),
    (.unavailable, some (!(moment.before t.available))),
    (.reciprocal, s.reciprocal), (.homogeneous, s.homogeneous),
    (.termsMet, s.termsMet), (.allowed, s.allowed), (.valid, s.valid),
    (.zero, some (decide (0 < n))),
    (.principal, some (decide (n ≤ balance))),
    (.statementLimit, some (decide (n ≤ notice))),
    (.titleLimit, some (decide (n ≤ title))),
    (.shortfall, some (d.reading == .partialAmount || n == min balance (min notice title)))]

def row (i : Input) (d : File) (xs : List Event) (e : Event) : Option Problem :=
  match e.fact with
  | .offsetApplied w n =>
    match d.ref e.id with
    | none => some (.missing e.id .reference)
    | some key =>
      match d.papers.read e with
      | none => some (.missing e.id .statement)
      | some s =>
        match d.titles s.title with
        | none => some (.missing e.id .title)
        | some t => assess i d xs e w n key s t
  | _ => none

def scan (i : Input) (d : File) (xs : List Event) : List Event → Option Problem
  | [] => none
  | e :: es => match row i d xs e with
    | some p => some p
    | none => scan i d (xs ++ [e]) es


def check (i : Input) (d : File) : Except Problem Unit :=
  match scan i d [] (Life.visible i.raw) with
  | some p => .error p
  | none => .ok ()

variable {i : Input} {d : File} {xs ys es : List Event} {e : Event}
  {w n key : Nat} {s : B.Statement} {t : B.Title}

private theorem tests_cons {id : EventId} {r : Reason} {v : Option Bool}
    {more : List (Reason × Option Bool)} :
    tests id ((r,v)::more) = none ↔ v = some true ∧ tests id more = none := by
  cases v with
  | none => simp [tests]
  | some b => cases b <;> simp [tests]

private theorem signed_iff {a : Person} :
    signed i w a = true ↔ B.Signed i.raw.terms i.rules.offsetBy w a := by
  unfold signed B.Signed
  cases i.rules.offsetBy <;> simp


structure Valid (i : Input) (d : File) (xs : List Event) (e : Event)
    (w n key : Nat) (s : B.Statement) : Prop where
  ref : d.ref e.id = some key
  statement : d.statements key = some s
  title : (d.titles s.title).isSome = true
  paper : B.Evidence i.raw.terms i.rules d.papers xs e w n s
  positive : 0 < n
  fits : n ≤ (Compare.B.totals i.raw.terms xs).left
  notice : n ≤ s.declared - spent d key xs
  full : d.reading = .partialAmount ∨
    n = min (Compare.B.totals i.raw.terms xs).left
      (min (s.declared - spent d key xs) (B.free d.papers s.title xs))

private theorem assess_iff (ref : d.ref e.id = some key) (read : d.papers.read e = some s)
    (title : d.titles s.title = some t) :
    assess i d xs e w n key s t = none ↔ Valid i d xs e w n key s := by
  have doc : d.statements key = some s := by
    unfold B.Papers.read at read
    change ((d.ref e.id).bind d.statements).bind _ = _ at read
    rw [ref] at read
    cases h : d.statements key with
    | none => simp [h] at read
    | some b =>
      simp [h] at read
      split at read <;> simp_all
  have same : d.papers.titles s.title = t := by simp [File.papers,title]
  have timing :
      (s.received.map fun date => !((Compare.A.atEvent e).before date)) = some true ↔
        ∃ date, s.received = some date ∧ (Compare.A.atEvent e).before date = false := by
    cases s.received <;> simp
  simp only [assess,tests_cons,timing,signed_iff,Option.some.injEq,
    Bool.not_eq_true, bne_iff_ne, beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · rintro ⟨receipt,byOk,other,holder,seen,r,h,tm,a,v,pos,fit,capacity,room,full,_⟩
    refine ⟨ref,doc,by simp [title],⟨read,byOk,other,?_,?_,receipt,r,h,tm,a,v,?_,room⟩,
      pos,fit,capacity,full⟩
    · rw [same]; exact holder
    · rw [same]; simpa using seen
    · omega
  · intro ok
    have p := ok.paper
    refine ⟨p.service,p.mode,p.title,?_,?_,p.reciprocal,p.homogeneous,p.termsMet,
      p.allowed,p.valid,ok.positive,ok.fits,ok.notice,p.room,ok.full,rfl⟩
    · rw [←same]; exact p.holder
    · rw [←same]; simpa using p.available

theorem row_iff (fact : e.fact = .offsetApplied w n) :
    row i d xs e = none ↔ ∃ k b, Valid i d xs e w n k b := by
  constructor
  · intro ok
    unfold row at ok
    rw [fact] at ok
    cases ref : d.ref e.id with
    | none => simp [ref] at ok
    | some k =>
      cases read : d.papers.read e with
      | none => simp [ref,read] at ok
      | some b =>
        cases title : d.titles b.title with
        | none => simp [ref,read,title] at ok
        | some t =>
          exact ⟨k,b,(assess_iff ref read title).mp (by simpa [ref,read,title] using ok)⟩
  · rintro ⟨k,b,v⟩
    rcases Option.isSome_iff_exists.mp v.title with ⟨t,h⟩
    simpa [row,fact,v.ref,v.paper.paper,h] using
      (assess_iff v.ref v.paper.paper h).mpr v

private theorem scan_iff :
    scan i d xs es = none ↔
      ∀ u z v, es = u ++ z :: v → row i d (xs ++ u) z = none := by
  induction es generalizing xs with
  | nil =>
    refine ⟨?_,fun _ => rfl⟩
    intro _ u z v cut
    cases u <;> contradiction
  | cons a tail ih =>
    have step : scan i d xs (a :: tail) = none ↔
        row i d xs a = none ∧ scan i d (xs ++ [a]) tail = none := by
      cases h : row i d xs a <;> simp [scan,h]
    rw [step,ih]
    constructor
    · rintro ⟨here,rest⟩ u z v cut
      cases u with
      | nil =>
        have eq : a = z := (List.cons.inj cut).1
        subst z;simpa using here
      | cons b u =>
        obtain ⟨rfl,c⟩ := List.cons.inj cut
        simpa using rest u z v c
    · intro h
      exact ⟨by simpa using h [] a tail rfl,
        fun u z v cut => by simpa using h (a::u) z v (by rw [cut];rfl)⟩

theorem check_iff :
    check i d = .ok () ↔
      ∀ u z v who amount, Life.visible i.raw = u ++ z :: v →
        z.fact = .offsetApplied who amount →
          ∃ k b, Valid i d u z who amount k b := by
  have ok : check i d = .ok () ↔ scan i d [] (Life.visible i.raw) = none := by
    cases h : scan i d [] (Life.visible i.raw) <;> simp [check,h]
  rw [ok,scan_iff]
  constructor
  · intro h u z v who amount cut fact
    exact (row_iff fact).mp (by simpa using h u z v cut)
  · intro h u z v cut
    rw [List.nil_append]
    cases fact : z.fact <;> try (simp [row,fact];done)
    case offsetApplied who amount =>
      exact (row_iff fact).mpr (h u z v who amount cut fact)

theorem documented (ok : check i d = .ok ()) :
    B.Documented i.raw.terms i.rules d.papers (Life.visible i.raw) := by
  intro u z v who amount cut fact
  obtain ⟨_,b,h⟩ := check_iff.mp ok u z v who amount cut fact
  exact ⟨b,h.paper⟩

theorem titleLimit (ok : check i d = .ok ()) (cut : Life.visible i.raw = xs ++ ys)
    (title : d.titles key = some t) : B.used d.papers key xs ≤ t.face := by
  have bound := B.title_limits (documented ok) cut key
  have h : d.papers.titles key = t := by simp [File.papers,title]
  rwa [h] at bound

theorem spent_append (d : File) (key : Nat) (xs ys : List Event) :
    spent d key (xs ++ ys) = spent d key xs + spent d key ys := by
  induction xs with
  | nil => simp [spent]
  | cons e xs ih => simp [spent,ih,Nat.add_assoc]


theorem statementLimit (ok : check i d = .ok ()) (cut : Life.visible i.raw = xs ++ ys)
    (doc : d.statements key = some s) : spent d key xs ≤ s.declared := by
  have go (rest front : List Event) (seq : Life.visible i.raw = front ++ (rest ++ ys))
      (prev : spent d key front ≤ s.declared) : spent d key (front ++ rest) ≤ s.declared := by
    induction rest generalizing front with
    | nil => simpa using prev
    | cons a tail ih =>
      have next : spent d key (front ++ [a]) ≤ s.declared := by
        rw [spent_append,spent,spent,Nat.add_zero]
        cases fact : a.fact <;> try (simp [debit,fact,prev];done)
        case offsetApplied who amount =>
          obtain ⟨k,b,v⟩ := check_iff.mp ok front a (tail ++ ys) who amount seq fact
          simp only [debit,fact,v.ref,Option.some.injEq]
          split
          · next eq =>
            subst k
            have eqs : b = s := Option.some.inj (v.statement.symm.trans doc)
            subst b
            have bound := v.notice
            omega
          · simpa using prev
      simpa using ih (front ++ [a]) (by rw [List.append_assoc]; exact seq) next
  exact go xs [] cut (Nat.zero_le _)


theorem wholeAmount (ok : check i d = .ok ()) (reading : d.reading = .whole)
    (cut : Life.visible i.raw = xs ++ e :: ys) (fact : e.fact = .offsetApplied w n)
    (ref : d.ref e.id = some key) (doc : d.statements key = some s) :
    n = min (Compare.B.totals i.raw.terms xs).left
      (min (s.declared - spent d key xs) (B.free d.papers s.title xs)) := by
  obtain ⟨k,b,v⟩ := check_iff.mp ok xs e ys w n cut fact
  have keq := Option.some.inj (v.ref.symm.trans ref)
  subst k
  have seq := Option.some.inj (v.statement.symm.trans doc)
  subst b
  simpa [reading] using v.full


theorem noOffsets (d : File)
    (noneHere : ∀ a ∈ Life.visible i.raw, ∀ who amount, a.fact ≠ .offsetApplied who amount) :
    check i d = .ok () := by
  apply check_iff.mpr
  intro u a v who amount cut fact
  have mem : a ∈ Life.visible i.raw := by
    rw [cut]; exact List.mem_append_of_mem_right _ (.head ..)
  exact False.elim (noneHere a mem who amount fact)



theorem booked {answer : Answer} (run : Life.Model.evaluate i = .ok answer)
    (ok : check i d = .ok ()) (cut : Life.visible i.raw = xs ++ e :: ys)
    (fact : e.fact = .offsetApplied w n) :
    ∃ k b, Valid i d xs e w n k b ∧
      answer.book.cost e.id .credited = n ∧ answer.book.cost e.id .excess = 0 ∧
      ∃ why, why ≠ "" ∧ answer.book.lookup e.id = some
        ⟨e,(Compare.B.totals i.raw.terms xs).left,.offset w b.byWhom why⟩ := by
  obtain ⟨k,b,v⟩ := check_iff.mp ok xs e ys w n cut fact
  obtain ⟨_,_,_,_,⟨why,meaning,line⟩,paid,extra,_⟩ := B.offset_at run cut fact
  have signer : B.signer i.raw.terms i.rules w = b.byWhom := by
    rcases v.paper.mode with ⟨m,byWhom⟩ | ⟨m,byWhom⟩ <;> simp [B.signer,m,byWhom]
  rw [signer] at line
  exact ⟨k,b,v,paid,extra,why,meaning,line⟩

end Revision.Notice

import Dogma.CessionTermsAt

set_option autoImplicit false
namespace Dogma.Cession.TermsAt
open Mail


private def left (r : Right) (n : Nat) : Right := {r with b := {r.b with units := n}}

private theorem fromFirst (b : Box) (s : State) (r : Right) (n : Nat)
    (orig : s.first = r.b.creditor) (hist : s.history = [])
    (old : s.current = left r n) (p : Item Delivery) :
    discharge b s p = if r.b.direct p then min n p.what.units else 0 := by
  by_cases a : p.what.recipient = r.b.creditor <;>
    simp [discharge,participant,addressee,orig,hist,old,left,target,Mail.last,Bond.direct,a]

private theorem rest (b : Box) (r : Right) (d : Moment) (ps : List (Item Delivery))
    (s z : State) (n : Nat) (orig : s.first = r.b.creditor) (hist : s.history = [])
    (old : s.current = left r n)
    (h : run b s ((ps.filter fun p => p.time.through d).map
        fun p => ⟨p.uid,p.deal,p.time,.pay p.what⟩) = some z) :
    z.current.b.units = n - volume r.b d ps := by
  induction ps generalizing s n with
  | nil =>
    change some s = some z at h
    cases h
    rw [old]; rfl
  | cons p ps ih =>
    rw [List.filter_cons] at h
    rw [volume]
    by_cases t : p.time.through d = true
    · rw [if_pos t,List.map_cons,run,Option.bind_eq_some] at h
      obtain ⟨u,step,tail⟩ := h
      simp only [Mail.next] at step
      split at step
      · contradiction
      split at step
      · contradiction
      cases step
      have w : (consume b s p).current = left r (n - discharge b s p) := by
        simp only [consume,old,left]
      have k := ih (consume b s p) _ orig hist w tail
      rw [k,fromFirst b s r n orig hist old p]
      cases r.b.direct p <;> simp [t] <;> omega
    · rw [if_neg t] at h
      simpa [t] using ih s n orig hist old h

theorem payment_iff {f : File} {s z : State} (h : ledger f = some (s,z)) (amount : Nat) :
    z.current.b.units = amount ↔
    ∃ paid, Received f.initial.b f.move.date f.payments paid ∧
      amount + paid = f.initial.b.units := by
  have n := rest f.box f.initial f.move.date f.payments (beginAt f.initial) s
    f.initial.b.units rfl rfl rfl ((run_iff ..).mpr ((ledger_iff ..).mp h).1.prior)
  obtain ⟨u,_,_,p,_⟩ := balanceAt h
  simp only [← received_iff]
  constructor
  · intro eq
    exact ⟨_,rfl,by omega⟩
  · rintro ⟨_,rfl,g⟩
    omega

theorem payment {f : File} {s z : State} (h : ledger f = some (s,z)) :
    z.current.b.units = (Dogma.balance f.initial.b f.move.date f.payments).openAmount := by
  obtain ⟨n,v,g⟩ := (payment_iff h _).mp rfl
  simp only [Dogma.balance,settle,(received_iff ..).mpr v]
  omega



variable {α : Type}

structure Clause (α : Type) where
  subject : Address
  holder : Person
  starts : Moment
  stops : Option Moment
  value : α
  deriving Repr, DecidableEq

def active (p : Person) (a : Address) (d : Moment) (x : Clause α) :=
  x.subject == a && x.holder == p && x.starts.through d && !x.stops.any (·.through d)

def Applies (p : Person) (a : Address) (d : Moment) (x : Clause α) :=
  x.subject = a ∧ x.holder = p ∧ x.starts.through d = true ∧
    ∀ u, x.stops = some u → d.earlier u = true

theorem active_iff (p a d) (x : Clause α) :
    active p a d x = true ↔ Applies p a d x := by
  have u (t : Moment) : t.through d = false ↔ d.earlier t = true := by
    rw [← Bool.not_eq_true,Moment.through_iff,Moment.before_iff]; omega
  cases k : x.stops <;> simp [active,Applies,k,Option.any,u,and_assoc]

def contents (p : Person) (xs : List (Clause α)) : Book (List α) :=
  fun a d => (xs.filter (active p a d)).map Clause.value

theorem contents_iff (p : Person) (xs : List (Clause α)) (a d y) :
    y ∈ contents p xs a d ↔ ∃ x ∈ xs, Applies p a d x ∧ x.value = y := by
  simp [contents,List.mem_map,List.mem_filter,active_iff,and_assoc]


def deliver (f : File) (xs : List (Clause α)) :=
  (xs.filter (active f.move.old (identify f.initial) f.move.date)).map
    fun x => {x with holder := f.move.next}

theorem deliver_iff (f : File) (xs : List (Clause α)) (y : Clause α) :
    y ∈ deliver f xs ↔ ∃ x ∈ xs, Applies f.move.old (identify f.initial) f.move.date x ∧
      {x with holder := f.move.next} = y := by
  simp [deliver,List.mem_map,List.mem_filter,active_iff,and_assoc]

theorem inventory {f : File} {xs : List (Clause α)} {r : Rules} {a : Report (List α)}
    (ok : decideAt f (contents f.move.old xs) r = some a) :
    a.terms.other = (deliver f xs).map Clause.value ∧
    a.terms = readAt (contents a.acquired.current.b.creditor (deliver f xs))
      a.acquired.current a.date := by
  obtain ⟨g,d,prior,post⟩ := sameTerms ok
  have src := (origin ((ledger_iff ..).mp g).1).2.2
  have id₁ := congrArg identify src
  change identify a.prior.current = identify f.initial at id₁
  have e := ((ledger_iff ..).mp g).2
  have id₂ : identify a.acquired.current = identify f.initial := by rw [e]; exact id₁
  have buyer : a.acquired.current.b.creditor = f.move.next := by rw [e]; rfl
  have values : a.terms.other = (deliver f xs).map Clause.value := by
    rw [prior,readAt,contents,id₁,deliver,List.map_map]
    rfl
  have all : (deliver f xs).filter (active f.move.next (identify f.initial) f.move.date)
      = deliver f xs := by
    have keep : ∀ y ∈ deliver f xs, active f.move.next (identify f.initial) f.move.date y = true := by
      intro y m
      obtain ⟨x,_,u,rfl⟩ := (deliver_iff ..).mp m
      exact (active_iff ..).mpr ⟨u.1,rfl,u.2.2⟩
    exact allSeen _ _ keep
  refine ⟨values,?_⟩
  have due := congrArg Terms.due post
  change a.terms.due = a.acquired.current.terms.due at due
  rw [d,readAt,contents,buyer,id₂,all,← due,← values]



def usable (test : α → Moment → Bool) (t : Moment) (a : Report (List α)) :=
  a.date.through t && a.terms.due.through t && a.terms.other.all (fun x => test x t)

theorem usable_iff {f : File} {xs : List (Clause α)} {r : Rules} {a : Report (List α)}
    (ok : decideAt f (contents f.move.old xs) r = some a)
    (test : α → Moment → Bool) (t : Moment) :
    usable test t a = true ↔ f.move.date.through t = true ∧
    f.initial.terms.due.through t = true ∧
    ∀ x ∈ xs, Applies f.move.old (identify f.initial) f.move.date x → test x.value t = true := by
  obtain ⟨g,d,_,post⟩ := sameTerms ok
  have due := congrArg Terms.due post
  change a.terms.due = a.acquired.current.terms.due at due
  obtain ⟨_,_,_,_,_,_,_,terms,_⟩ := balanceAt g
  rw [usable,d,due,terms,(inventory ok).1]
  simp only [Bool.and_eq_true,and_assoc,List.all_eq_true,List.mem_map,deliver_iff]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  constructor
  · intro h x m v
    exact h _ ⟨_,⟨x,m,v,rfl⟩,rfl⟩
  · rintro h y ⟨w,⟨x,m,v,rfl⟩,rfl⟩
    exact h x m v



def response (f : File) (book : Book α) (r : Rules) (v : Defence.Reading)
    (p : Defence.Plea) :=
  (decideAt f book r).bind fun a =>
    if sequenceOK f.box f.move f.asOf &&
       f.payments.all (fun x => !x.time.through f.asOf || x.time.through f.move.date)
    then Defence.file .notified v f.initial f.box (f.journal a.prior) p
      a.acquired.current.b.creditor f.asOf f.asOf
    else none

def Timely (f : File) (v : Defence.Reading) (p : Defence.Plea) :=
  let ds := Defence.arrivals f.box [f.move] f.asOf
  p.learned.through f.asOf = true ∧
  p.key = f.move.key ∧ p.debtor = f.move.debtor ∧ p.proved = true ∧
  p.arisen.through p.available = true ∧ p.arisen.through p.learned = true ∧
  p.available.through f.asOf = true ∧ p.against = f.move.old ∧
  (∀ d ∈ ds, p.arisen.through d = true) ∧
  (v = .basis ∨ ∀ d ∈ ds, p.available.through d = true)

theorem response_iff {f : File} {book : Book α} {r : Rules} {a : Report α}
    (ok : decideAt f book r = some a) (v : Defence.Reading) (p : Defence.Plea) :
    response f book r v p = some true ↔
      ConsistentDates f.box f.move f.asOf ∧
      (∀ x ∈ f.payments, x.time.through f.asOf = true → x.time.through f.move.date = true) ∧
      Timely f v p := by
  have h := (sameTerms ok).1
  obtain ⟨g,e⟩ := (ledger_iff ..).mp h
  obtain ⟨_,_,_,_,buyer,_,_,_,hist,old⟩ := balanceAt h
  obtain ⟨_,key,debtor,_,ne,_⟩ := g.same
  have k : a.acquired.current.b.key = f.move.key := by rw [e]; exact key
  have d : a.acquired.current.b.debtor = f.move.debtor := by rw [e]; exact debtor
  have u : f.asOf.through f.asOf = true := by simp [Moment.through]
  have guardEq (x : Item Delivery) :
      (!x.time.through f.asOf || x.time.through f.move.date) = true ↔
      (x.time.through f.asOf = true → x.time.through f.move.date = true) := by
    cases x.time.through f.asOf <;> simp
  simp only [response,ok,Option.bind]
  split
  · rename_i good
    simp only [Bool.and_eq_true,List.all_eq_true,guardEq,sequence_iff] at good
    rw [and_iff_right good.1,and_iff_right good.2]
    simp only [Defence.file,replay h f.asOf g.date,Option.bind,Option.some.injEq,
      Defence.put_iff,Defence.reply_iff,Defence.Existing,Defence.carried,Defence.returned,
      Defence.along,hist,old,buyer,k,d,u,g.date,ne,Timely]
    simp [Defence.along,ne,g.date,and_assoc]
  · rename_i bad
    simp only [Bool.and_eq_true,List.all_eq_true,guardEq,sequence_iff] at bad
    exact iff_of_false (by intro eq; cases eq) (fun u => bad ⟨u.1,u.2.1⟩)



theorem demand_iff {f : File} {s z : State} (h : ledger f = some (s,z)) (x : Demand) :
    z.current.b.matches x = true ↔ x.byWhom = f.move.next ∧
      s.current.b.matches {x with byWhom := f.move.old} = true := by
  obtain ⟨g,rfl⟩ := (ledger_iff ..).mp h
  simp [Bond.matches,successor,replace,g.same.2.2.2.1,and_assoc,eq_comm (a := x.byWhom)]

def exercise (test : α → Moment → Bool) (t : Moment) (x : Demand) (a : Report (List α)) :=
  a.acquired.current.b.matches x && usable test t a

theorem exercise_iff {f : File} {xs : List (Clause α)} {r : Rules} {a : Report (List α)}
    (ok : decideAt f (contents f.move.old xs) r = some a)
    (test : α → Moment → Bool) (t : Moment) (x : Demand) :
    exercise test t x a = true ↔
    x.byWhom = f.move.next ∧
    a.prior.current.b.matches {x with byWhom := f.move.old} = true ∧
    f.move.date.through t = true ∧ f.initial.terms.due.through t = true ∧
    ∀ y ∈ xs, Applies f.move.old (identify f.initial) f.move.date y → test y.value t = true := by
  rw [exercise,Bool.and_eq_true,demand_iff (sameTerms ok).1,usable_iff ok,and_assoc]


def snapshot (f : File) (book : Book α) (r : Rules) :=
  (decideAt f book r).map fun a =>
    (a.prior.current.b.creditor,a.acquired.current.b.creditor,a.acquired.current.b.debtor,
      a.date,a.acquired.current.b.units,a.terms)



theorem snapshot_iff (f : File) (book : Book α) (r : Rules) (old buyer debtor : Person)
    (time : Moment) (n : Nat) (terms : Terms α) :
    snapshot f book r = some (old,buyer,debtor,time,n,terms) ↔
    r.law = .no ∧ r.contract = .no ∧ (∃ s, Facts f s) ∧
    old = f.move.old ∧ buyer = f.move.next ∧ debtor = f.initial.b.debtor ∧
    time = f.move.date ∧ 0 < n ∧
    (∃ paid, Received f.initial.b f.move.date f.payments paid ∧ n + paid = f.initial.b.units) ∧
    terms.due = f.initial.terms.due ∧ terms.other = book (identify f.initial) f.move.date := by
  cases eq : decideAt f book r with
  | none =>
    apply iff_of_false (by simp [snapshot,eq])
    rintro ⟨l,c,⟨s,h⟩,_⟩
    obtain ⟨a,j,_⟩ := (exists_iff f book r s).mpr ⟨l,c,h⟩
    rw [eq] at j
    contradiction
  | some a =>
    obtain ⟨l,c,t⟩ := (decide_iff ..).mp eq
    obtain ⟨h,d,w,_⟩ := sameTerms eq
    obtain ⟨_,_,_,pos,b,_,u,_⟩ := balanceAt h
    have initial := (origin t.facts).2.2
    have full : a.terms = readAt book f.initial f.move.date := by
      rw [w,initial]; rfl
    have facts : ∃ s, Facts f s := ⟨_,t.facts⟩
    cases terms with
    | mk due other =>
      simp only [snapshot,eq,Option.map,Option.some.injEq,Prod.mk.injEq,
        l,c,facts,t.facts.same.2.2.2.1,b,u,d,full,readAt,Terms.mk.injEq,
        ← payment_iff h,true_and]
      constructor
      · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,rfl,rfl,pos,rfl,rfl,rfl⟩
      · rintro ⟨rfl,rfl,rfl,rfl,_,rfl,rfl,rfl⟩
        exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Dogma.Cession.TermsAt

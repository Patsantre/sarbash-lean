import Dogma.RecourseExamples
import Dogma.ThirdOffset



set_option autoImplicit false
namespace Dogma.Plural.Against
open Passive

inductive View where | receipt | dispatch
  deriving Repr, DecidableEq
inductive Speaker where | borrower | lender
  deriving Repr, DecidableEq

structure Case where
  loan : Debt
  via : Person
  term : Offset.Term
  price : Offset.Claim
  said : Item Offset.Statement
  speaker : Speaker
  bars : List Offset.Stop := []
  deriving Repr, DecidableEq

def main (a : Case) : Offset.Claim :=
  {b:=a.loan.file.route a.via a.loan.file.group.holders.one,term:=a.term,bars:=a.bars}


def orderedMail (a : Case) :=
  match a.said.what.received with
  | none => true
  | some k => a.said.time.through k

theorem mail_iff (a) : orderedMail a=true ↔
    ∀ k, a.said.what.received=some k → a.said.time.through k=true := by
  cases h : a.said.what.received <;> simp [orderedMail,h]

def letter (v : View) (a : Case) : Item Offset.Statement :=
  match v with
  | .receipt => a.said
  | .dispatch => if orderedMail a then
      {a.said with what:={a.said.what with received:=some a.said.time}}
    else a.said

def file (v : View) (a : Case) : Offset.Pair :=
  match a.speaker with
  | .borrower => ⟨main a,a.price,letter v a,none⟩
  | .lender => ⟨a.price,main a,letter v a,none⟩

def entitled (v : View) (a : Case) (cut : Moment) :=
  ready a.loan && a.loan.file.group.payers.member a.via &&
    Offset.qualifies {} (file v a) cut

theorem entitled_iff (v : View) (a : Case) (cut : Moment) :
    entitled v a cut = true ↔ Ready a.loan ∧ a.via ∈ a.loan.file.group.payers.ids ∧
      Offset.Eligible {} (file v a) cut := by
  simp [entitled,Passive.ready_iff,Parties.member_iff,Offset.qualifies_iff,and_assoc]

def reverse (a : Case) :=
  a.price.b.debtor == a.loan.file.group.holders.one && a.price.b.creditor == a.via

theorem direction (v : View) (a : Case) (cut : Moment) (h : entitled v a cut = true) :
    reverse a = true := by
  have d := ((entitled_iff ..).mp h).2.2.2.1
  cases s : a.speaker <;> simp [Offset.Direction,file,s,main,File.route] at d <;>
    simp [reverse] <;> first | exact d | exact ⟨d.2.symm,d.1.symm⟩

theorem heard (a : Case) (cut : Moment) (h : entitled .receipt a cut = true) :
    ∃ k, a.said.what.received = some k ∧ a.said.time.through k = true ∧ k.through cut = true := by
  obtain ⟨k,w,t,m,_⟩ := ((entitled_iff ..).mp h).2.2.2.2.2.2
  cases s : a.speaker <;> exact ⟨k,by simpa [file,s,letter] using w,
    by simpa [file,s,letter] using t,by simpa [file,s,Offset.operative] using m⟩

structure Accounts where
  book : Passive.Book
  counter : Nat
  cash : Nat
  used : Nat
  deriving Repr, DecidableEq

def capacity (a : Case) := min a.said.what.amount a.price.b.units

def post (v : View) (a : Case) (cut : Moment) (z : Passive.Book) : Accounts :=
  let n := if entitled v a cut then min z.due (capacity a) else 0
  ⟨if n = 0 then z else credit z a.via n,a.price.b.units - n,sum z.credits,n⟩

def forWork (a : Case) (cut : Moment) (e : Step) :=
  match e.what.act with
  | .paid p q o n =>
    let b := a.price.b
    if e.time.through cut && e.deal == b.deal && e.what.which == b.key &&
        p == b.debtor && q == b.creditor && o == b.object && b.conduct == Mode.doAct
    then n else 0
  | _ => 0

theorem forWork_iff (a : Case) (cut : Moment) (e : Step) (n : Nat) (pos : 0 < n) :
    forWork a cut e = n ↔
    e.time.through cut = true ∧ e.deal = a.price.b.deal ∧ e.what.which = a.price.b.key ∧
    e.what.act = .paid a.price.b.debtor a.price.b.creditor a.price.b.object n ∧
    a.price.b.conduct = .doAct := by
  cases h : e.what.act <;> simp [forWork,h,Nat.ne_of_gt pos,Ne.symm (Nat.ne_of_gt pos),and_assoc]
  split
  · next ok =>
    obtain ⟨x,y,z,p,q,o,c⟩ := ok
    simp [x,y,z,p,q,o,c]
  · next bad =>
    constructor
    · intro h; omega
    · rintro ⟨x,y,z,p,q,o,_,c⟩
      exact (bad ⟨x,y,z,p,q,o,c⟩).elim

theorem separateCash (v : View) (a : Case) (cut : Moment) (e : Step)
    (ok : entitled v a cut = true) (h : 0 < forWork a cut e) : event a.loan e = none := by
  obtain ⟨_,_,k,_⟩ := (forWork_iff _ _ _ _ h).mp rfl
  have d := ((entitled_iff ..).mp ok).2.2.1
  have diff : a.price.b.key ≠ a.loan.file.key := by
    obtain ⟨_,_,_,x,y,_,_,diff,_⟩ := d
    rw [x,y] at diff
    cases s : a.speaker <;> simp [file,main,File.route,s] at diff
    · exact diff
    · exact Ne.symm diff
  simp [event,k,diff]

def feePaid (a : Case) (cut : Moment) : List Step → Nat
  | [] => 0
  | e::es => forWork a cut e + feePaid a cut es

def net (a : Case) (cut : Moment) (es : List Step) : Case :=
  {a with price:={a.price with b:={a.price.b with units:=a.price.b.units-feePaid a cut es}}}

def ledger (v : View) (a : Case) (cut : Moment) (es : List Passive.Step) :=
  if !orderedMail a then none else
  if a.price.b.key = a.loan.file.key then none else
  if es.all (fun e => e.uid != a.said.uid && e.time.earlier a.said.time) then
    (report a.loan cut es).map (post v (net a cut es) cut) else none

theorem ledger_iff (v : View) (a : Case) (cut : Moment) (es : List Passive.Step) (r : Accounts) :
    ledger v a cut es = some r ↔
      orderedMail a=true ∧ a.price.b.key ≠ a.loan.file.key ∧
      (∀ e ∈ es, e.uid ≠ a.said.uid ∧ e.time.earlier a.said.time = true) ∧
      Ready a.loan ∧ Trace.Admissible es ∧
      r = post v (net a cut es) cut (process a.loan (start a.loan) (Trace.snapshot es a.loan.file.deal cut)) := by
  cases m : orderedMail a
  · simp [ledger,m]
  rw [and_iff_right (rfl : true=true)]
  by_cases dup : a.price.b.key = a.loan.file.key
  · simp [ledger,m,dup]
  rw [and_iff_right dup]
  simp only [ledger,m,Bool.not_true,Bool.false_eq_true,dup,if_false,report,← Passive.ready_iff,← Trace.ordered_iff,List.all_eq_true,Bool.and_eq_true,
    bne_iff_ne]
  split <;> simp_all
  constructor
  · rintro ⟨_,⟨⟨a,b⟩,rfl⟩,e⟩;exact ⟨a,b,e.symm⟩
  · rintro ⟨a,b,rfl⟩;exact ⟨_,⟨⟨a,b⟩,rfl⟩,rfl⟩
  next bad =>
    intro h
    obtain ⟨x,m,f⟩ := bad
    have u := h x m
    rw [f u.1] at u
    cases u.2

theorem used_iff (v : View) (a : Case) (cut : Moment) (z : Passive.Book) (n : Nat) :
    (post v a cut z).used = n ∧ 0 < n ↔
      entitled v a cut = true ∧ 0 < n ∧ n ≤ a.said.what.amount ∧ n ≤ a.price.b.units ∧
      n ≤ z.due ∧ (n = a.said.what.amount ∨ n = a.price.b.units ∨ n = z.due) := by
  cases h : entitled v a cut <;> simp [post,h,capacity] <;> omega

theorem conserved (v : View) (a : Case) (cut : Moment) (z : Passive.Book) :
    let out := post v a cut z
    out.book.due + out.used = z.due ∧ out.counter + out.used = a.price.b.units ∧
    out.cash = sum z.credits ∧ sum out.book.credits = out.cash + out.used ∧
    out.book.excess = z.excess := by
  cases h : entitled v a cut <;> simp [post,h,capacity]
  split <;> simp [credit,sum] <;> omega

theorem priceBound (v : View) (a : Case) (cut : Moment) (es : List Step) (r : Accounts)
    (h : ledger v a cut es = some r) :
    r.counter + r.used + min (feePaid a cut es) a.price.b.units = a.price.b.units ∧
    r.used ≤ a.price.b.units - feePaid a cut es ∧
    (a.price.b.units ≤ feePaid a cut es → r.used = 0) := by
  obtain ⟨_,_,_,_,_,link⟩ := (ledger_iff ..).mp h
  have eq : r.counter + r.used = (net a cut es).price.b.units := by
    rw [link]; exact (conserved ..).2.1
  simp only [net] at eq
  omega

end Dogma.Plural.Against

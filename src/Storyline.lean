import Bridges
set_option autoImplicit false
namespace Life.Model.Examples

def t : Terms := ⟨701,10,20,30,40,100,true⟩
def e (id day : Nat) (fact : Fact) : Event := ⟨id,701,day,id,fact⟩
def roll : List Event := [
  e 1 1 .opened,
  e 2 2 (.security 20 60 true),
  e 3 3 (.agreed .creditorAndIncoming false true),
  e 4 4 (.noticeSent 3 40),
  e 5 5 (.noticeReceived 4),
  e 6 6 (.coverageDeadline 2 4 18),
  e 7 7 (.releaseDeclined 3 true),
  e 8 8 (.demand 20 100),
  e 9 9 (.demandReceived 8),
  e 10 10 (.replyDeadline 8 12),
  e 11 11 (.remedies 8 0 0 false),
  e 12 12 (.replySent 8 false),
  e 13 13 (.demand 40 25),
  e 14 14 (.replyReceived 12),
  e 15 15 (.demandReceived 13),
  e 16 16 (.paid 40 10 20 25),
  e 17 17 (.paid 30 10 20 30),
  e 19 19 (.paid 20 10 20 20),
  e 20 20 (.paid 30 10 30 25)]

def base : Rules :=
  { release := .establishedUnlessDeclined, afterRefusal := .residual,
    wording := .contextual, priority := .unresolved, contractualConsent := true,
    reading := Surety.contextual, breachD := some 8, breachN := some 8,
    funds := .ownExpense, offsetBy := .unverified, link := some ⟨13,2,20,some 8⟩ }
def wide := {base with reading := {base.reading with old := .whole}}
def cautious := {base with afterRefusal := .cautious}
def dispatch := {base with reading := {base.reading with reply := .dispatch}}
def printed := {base with wording := .inclusive}
def unsettled := {base with release := .unsettled}
def brief := {base with reading := {base.reading with filters := .isolated}}
def q (day : Day) : Query := ⟨t,day⟩
def ver (p : Rules) (xs : List Event := roll) : Version := ⟨xs,some 30,p⟩
def sample (day : Day) (p : Rules := base) : Input := (q day).input (ver p)
def test (xs : List Event) (day : Day) (p : Rules := base) : Input :=
  (q day).input (ver p xs)

def bit (n k : Nat) : Bool := decide ((n / 2^k) % 2 = 1)

def profile (n : Nat) : Rules :=
  { base with
    release := if bit n 0 then .unsettled else .establishedUnlessDeclined
    afterRefusal := if bit n 1 then .cautious else .residual
    wording := if bit n 2 then .inclusive else .contextual
    reading := {
      old := if bit n 3 then .whole else .byPerson
      notice := if bit n 4 then .receipt else .dispatch
      reply := if bit n 5 then .dispatch else .receipt
      refusal := if bit n 6 then .dispatch else .receipt
      filters := if bit n 7 then .isolated else .together } }

def see {α : Type} (i : Input) (f : Answer → α) := (evaluate i).toOption.map f
def result {α : Type} (i : Input) (f : Question α) := (evaluate i).toOption.bind f
def status (i : Input) : Option Error :=
  match evaluate i with | .ok _ => none | .error err => some err

def control (day : Day) (p : Rules := base) :=
  see (sample day p) (fun a =>
    (a.transfer.phase,a.transfer.mode?,a.transfer.original,a.transfer.incoming,
      a.book.remaining,a.spent,a.security.original.cover,a.security.incoming.cover,
      a.security.original.covered,a.security.original.maximum,a.call.bind Hearing.within))

def openSec := [e 1 1 .opened,e 2 2 (.security 20 60 true)]
def acceptance (sub rel : Bool) := openSec ++ [e 3 3 (.agreed .creditorAndIncoming sub rel)]
def consent := e 61 6 (.coverageConsent 2 3 30)
def approved := roll.take 6 ++ [consent] ++ roll.drop 6
def double := acceptance true true
def replacement := openSec ++ [e 3 3 .creditorConsent, e 4 4 (.agreed .originalAndIncoming false false),
  e 5 5 (.noticeSent 4 10),e 6 6 (.noticeReceived 5)]
def opposed (o b : Money) (z : Bool) :=
  openSec ++ [e 3 8 (.demand 20 100),e 4 8 (.demandReceived 3),e 5 8 (.replyDeadline 3 10),
    e 6 9 (.replySent 3 true),e 7 9 (.replyReceived 6),e 8 9 (.remedies 3 o b z)]
def swap (first : Bool) :=
  openSec ++ [e 3 3 .creditorConsent,e 4 4 (.agreed .originalAndIncoming false false),
    e 5 5 (.noticeSent 4 10)] ++
    (if first then [e 6 6 (.noticeReceived 5),e 7 6 (.paid 30 10 30 20)]
     else [e 7 6 (.paid 30 10 30 20),{e 6 6 (.noticeReceived 5) with order := 8}])
def withOffset := {base with offsetBy := .creditor}
def newPays := acceptance false false ++ [e 4 4 (.paid 30 10 20 100)]
def limits (n : Nat) := openSec ++ [e 3 8 (.paid 40 10 20 n)]
def missed := roll.take 11 ++ [e 12 12 (.replySent 8 false),
  {e 13 12 (.demand 40 25) with order := 13}]
def fallback (p : Rules := base) := {p with link := none}

end Life.Model.Examples

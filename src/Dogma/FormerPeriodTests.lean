import Dogma.FormerPeriodLimit

set_option autoImplicit false
namespace Dogma.Personal.Amend.FormerRate.Period.Tests

def people : Chain.Parties := ⟨8,96,10,20,30⟩
def original : Edition := ⟨71,1,⟨100,0,45⟩⟩
def file (t : Nat) (c : Nat := 99) : Loan := ⟨people,original,t,t,c,{},.final⟩
def mid : Update := ⟨people,⟨72,25,⟨80,25,45⟩⟩,false,true,none⟩
def top : Update := ⟨people,⟨73,35,⟨75,35,45⟩⟩,false,false,none⟩
def doc (x : Update) (e : Evidence) (r d : Nat) : Letter :=
  ⟨people,⟨x.version.key,r,d⟩,x.version.price,e⟩
def sign (x : Update) (e : Evidence) (r d : Nat) : Update :=
  {x with letter := some (doc x e r d)}

def deal (c := Cover.both) : Record := ⟨file 45,35,c⟩
def first (d : Nat) (e := Evidence.yes) : Edit :=
  ⟨sign mid e 25 25,d,some d⟩
def finalEdit : Edit := ⟨top,35,none⟩
def answer (f : Record) (xs : List Edit) :=
  (decideTerms f xs).map fun a =>
    (a.debt.value .both,a.basis.edition.key,a.basis.firstDay,a.limit f)

theorem period :
    answer deal [first 35,finalEdit]=[(101250,72,35,99000)] ∧
    answer deal [first 36,finalEdit]=[(101250,72,36,98000)] ∧
    answer deal [first 37,finalEdit]=[(101250,72,37,96000)] ∧
    answer deal [first 36 .no,finalEdit]=[(101250,71,35,98000)] ∧
    (101250,72,36,98000) ∈ answer deal [first 36 .unknown,finalEdit] ∧
    (101250,71,35,98000) ∈ answer deal [first 36 .unknown,finalEdit] := by
  repeat' first | apply And.intro | rfl | decide

def other (c : Cover) : Record :=
  {deal c with loan:={file 45 with first:=⟨71,1,⟨80,25,45⟩⟩}}
def rising : Edit := ⟨⟨people,⟨72,25,⟨100,10,45⟩⟩,false,false,none⟩,35,none⟩
def longer : Edit := ⟨{mid with otherHarm:=false},35,none⟩

theorem components :
    answer (other .both) [rising]=[(110000,71,35,99000)] ∧
    answer (other .principal) [rising]=[(110000,71,35,80000)] ∧
    answer {other .both with initialDay:=36} [longer]=[(100000,71,36,98000)] ∧
    answer {other .both with initialDay:=36} [{longer with firstDay:=36}]=[(98000,72,36,98000)] ∧
    answer {other .principal with initialDay:=36} [longer]=[(100000,72,35,80000)] := by
  repeat' first | apply And.intro | rfl

theorem document :
    answer deal [{first 36 with citedDay:=some 35},finalEdit]=[] ∧
    answer deal [{first 36 with citedDay:=none},finalEdit]=[] ∧
    answer deal [first 34,finalEdit]=[] ∧
    answer deal [first 46,finalEdit]=[] ∧
    answer deal [first 36 .conflict,finalEdit]=[] ∧
    answer deal [first 36,first 36]=[] ∧
    answer deal [first 36,{finalEdit with row:={top with link:={people with creditor:=21}}}]=[] ∧
    answer deal [finalEdit,first 36]=[] := by
  repeat' first | apply And.intro | rfl
end Dogma.Personal.Amend.FormerRate.Period.Tests

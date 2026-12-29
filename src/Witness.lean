import Versions
import Call



set_option autoImplicit false
namespace Life.VChecks
open Model

def t : Terms := ⟨7,1,2,3,4,100,true⟩
def p : Rules :=
  { release := .establishedUnlessDeclined, afterRefusal := .residual,
    wording := .contextual, priority := .unresolved, contractualConsent := true,
    reading := Surety.contextual, breachD := some 1, breachN := some 3,
    funds := .ownExpense, offsetBy := .creditor }
def e (id day : Nat) (f : Fact) : Event := ⟨id,7,day,id,f⟩
def op := e 1 1 .opened
def sec := e 2 1 (.security 2 50 true)
def ag := e 3 3 (.agreed .creditorAndIncoming false false)
def paid (id who n : Nat) := e id id (.paid who 1 who n)
def rec (id src : Nat) : Recourse := ⟨id,src,.equalPair⟩
def inp (es : List Event) (day := 12) (r := p) (terms := t) : Input :=
  ⟨⟨terms,day,es⟩,some day,r⟩
def get {α : Type} (i : Input) (f : Answer → α) := (evaluate i).toOption.map f
def markOffset := inp [op,e 2 2 (.offsetApplied 2 35)] 2
  {p with reimbursements := [rec 2 1]}
def badMark := inp [op] 1 {p with link := some ⟨1,1,2,none⟩}
def badRec := inp [op] 1 {p with reimbursements := [rec 1 1]}
def futureMark := inp [op] 1 {p with link := some ⟨8,2,2,some 3⟩}
def usedLimit := inp [op,sec,ag,e 4 4 (.paid 4 1 2 50)] 4
def lostBar := inp [op,sec,e 3 2 (.demand 2 100),e 4 2 (.remedies 3 100 0 false)] 2
  {p with breachD := none}
def partCall (n : Nat) := inp [op,sec,e 3 2 (.demand 2 n),e 4 2 (.demandReceived 3),
    e 5 2 (.replyDeadline 3 3),e 6 3 (.paid 2 1 2 n),e 7 3 (.remedies 3 0 0 false),
    e 8 4 (.demand 4 n)] 4 {p with link := some ⟨8,2,2,some 3⟩}
def over := [op,paid 2 2 115]
def back := inp (over ++ [e 3 3 (.paid 1 2 1 15)]) 3
  {p with reimbursements := [⟨3,2,.refund⟩]}
def release := e 3 3 (.agreed .creditorAndIncoming false true)
def veto := e 4 4 (.releaseDeclined 3 true)
def q : Query := ⟨t,4⟩
def versions : List Version :=
  [⟨[op,release],some 4,p⟩,⟨[op,release,veto],some 4,p⟩]

def fault (i : Input) : Option (EventId × String) :=
  match evaluate i with
  | .error (.badAnnotation id field _) => some (id,field)
  | _ => none

theorem visibleAnnotations :
    fault badMark = some (1,"link.call") ∧
    fault badRec = some (1,"reimbursements.payment") ∧
    fault markOffset = some (2,"reimbursements.payment") ∧
    get futureMark (fun a => a.book.remaining) = some 100 := ⟨rfl,rfl,rfl,rfl⟩

theorem spentExample :
    get usedLimit (fun a => (a.book.remaining,a.spent,a.security.original.covered,
      a.security.incoming.covered,a.security.incoming.maximum)) =
      some (50,50,some 0,none,none) := rfl



theorem exhausted {i : Input} {a : Answer} (d : Derivation i a)
    {s : Surety.Contract} (found : a.security.contract = some s)
    (spent : a.spent = s.limit) {x : Surety.Position}
    (sideOf : x = a.security.original ∨ x = a.security.incoming)
    {n : Money} (given : x.maximum = some n) : n = 0 := by
  by_cases ne : n = 0
  · exact ne
  obtain ⟨_,_,s',hs',le⟩ := bounded d sideOf given (Nat.pos_of_ne_zero ne)
  have eq := Option.some.inj (hs'.symm.trans found)
  rw [eq,spent] at le
  exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_right (by simpa using le : n + s.limit ≤ 0 + s.limit))

theorem blockedExample :
    get lostBar (fun a => (a.security.original.remedies.bar,
      a.security.original.together.value, a.security.original.maximum)) =
      some (.barred,some false,none) := rfl



theorem blockedMaximum {s : Surety.Contract} (sub : s.subsidiary = true)
    (c : Surety.Cover) (amt base : Option Money) (br g : Option Bool)
    {m : Money}
    (given : Surety.maximum
      (Surety.access (some s) c amt br (Surety.gate .together g .barred)) amt base = some m) :
    m = 0 := by
  have casesG : Surety.gate .together g .barred = .preliminaryFailed ∨
      Surety.gate .together g .barred = .prohibited := by
    unfold Surety.gate
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases casesG with eq | eq <;> rw [eq] at given <;>
    simp [Surety.access,sub] at given
  all_goals repeat' split at given
  all_goals simp [Surety.maximum] at given
  all_goals exact given.symm

theorem partialDemand :
    get (partCall 20) (fun a => (a.book.remaining,a.security.original.remedies.base,
       a.call.bind Hearing.within)) = some (80,some 20,none) := rfl

theorem refundBoundary :
    get (inp over 2) (fun a => (a.review 2 .refund).toOption.map Ledger.Claim.due) =
       some (some 15) ∧
    (evaluate back).toOption = none := ⟨rfl,rfl⟩

theorem splitEvent {x : Event} {xs : List Event} (mem : x ∈ xs) :
    ∃ front rest, xs = front ++ x :: rest := by
  induction mem with
  | head => exact ⟨[],_,rfl⟩
  | tail y _ ih =>
    obtain ⟨a,b,h⟩ := ih
    exact ⟨y :: a,b,by rw [h]; rfl⟩

theorem rejectCreditor {h c : History} (ok : Timeline.prepare h = .ok c)
    {x : Event} (mem : x ∈ c.events) {payee whom n : Nat}
    (paidByCreditor : x.fact = .paid c.terms.creditor payee whom n) : False := by
  have valid := (Timeline.prepared ok).valid
  obtain ⟨front,rest,eq⟩ := splitEvent mem
  have named := (valid.atRow front x rest eq).named
  rw [paidByCreditor] at named
  have dist := valid.distinct
  simp [Timeline.Named, Timeline.nonCreditor, Timeline.debtorRole,
    dist.1,dist.2.1,dist.2.2.1] at named

theorem viaVersions :
    common q amount [] = none ∧ common q amount versions = some 100 ∧
    common q oldParty versions = none ∧ common q newParty versions = some true ∧
    common q amount (versions ++ [⟨[op],some 3,p⟩]) = none ∧
    common q amount (versions ++ [⟨[],some 4,p⟩]) = none ∧
    common q amount (versions ++ versions) = some 100 :=
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩


theorem foreignBlocks {u : Query} {vs : List Version} {v : Version} (mem : v ∈ vs)
    {x : Event} (inRow : x ∈ v.events) (other : x.debt ≠ u.terms.debt) :
    common u amount vs = none := by
  obtain ⟨err,bad⟩ := Timeline.reject_foreign (h := (u.input v).raw) inRow other
  exact gap mem (by simp [Model.read,evaluate,bad,Except.toOption])

end Life.VChecks

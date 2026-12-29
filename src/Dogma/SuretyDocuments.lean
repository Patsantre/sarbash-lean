import Dogma.SuretyParts
set_option autoImplicit false
namespace Dogma.Personal.Papers
open Transfer Exceptions
inductive Reading where | printed1213 | forDebtor
  deriving Repr, DecidableEq
inductive What where | underlying | accessory | own | receipt | endorsement
  deriving Repr, DecidableEq
inductive View where | perfect | constituteOther
  deriving Repr, DecidableEq
structure Act where
  byParty : Person
  toParty : Person
  key : Key
  category : What
  quantity : Nat
  when : Moment
  deriving Repr, DecidableEq

def wanted (v : Reading) : What → Bool
  | .receipt => false
  | .own => decide (v=.printed1213)
  | .underlying | .accessory => decide (v=.forDebtor)
  | .endorsement => true
def amount (z : Result) (i : Instrument) (q : What) (cut : Moment) (a : Act) :=
  if a.byParty=i.creditor ∧ a.toParty=i.surety ∧ a.category=q ∧
    (if q=.endorsement then z.terms.security=some a.key
        else a.key=(if q=.own then i.id else z.successor.key)) ∧ z.date.earlier a.when=true ∧
    a.when.through cut=true then a.quantity else 0
theorem guard (g : Prop) [Decidable g] (x n : Nat) (p : 0<n) :
    (if g then x else 0)=n ↔ g ∧ x=n := by by_cases h : g <;> simp [h,(Nat.ne_of_gt p).symm]
theorem action (z : Result) (i : Instrument) (q : What) (cut : Moment) (a : Act)
    (n : Nat) (pos : 0<n) : amount z i q cut a=n ↔
    a.byParty=i.creditor ∧ a.toParty=i.surety ∧ a.category=q ∧
    (if q=.endorsement then z.terms.security=some a.key
        else a.key=(if q=.own then i.id else z.successor.key)) ∧ z.date.earlier a.when=true ∧
    a.when.through cut=true ∧ a.quantity=n := by
  unfold amount
  rw [guard _ _ _ pos]; simp only [and_assoc]

def check (paid documents rights : Nat) (other : Bool) : Option (Nat × Nat × Nat) :=
  if documents>paid ∨ rights>paid ∨ (other=false ∧ rights≠0) then none
  else some (paid,paid-documents,if other then paid-rights else 0)
theorem check_iff (p d r n a b : Nat) (s : Bool) :
    check p d r s=some (n,a,b) ↔ n=p ∧ d+a=p ∧ r+b=(if s then p else 0) := by
  cases s <;> simp [check] <;> (repeat' split) <;> simp <;> omega

def applicable (z : Result) (q : What) :=
  q != .endorsement || z.terms.security.isSome

def capacity (z : Result) (a : Act) :=
  decide (a.quantity ≤ z.successor.units ∧
    (a.category=.endorsement → z.terms.security=some a.key))

def outstanding (z : Result) (v : Reading) (i : Instrument) (t : Moment)
    (q : What) (a : Act) (g : Bool) :=
  if g && wanted v q && applicable z q then z.successor.units-amount z i q t a else 0

def respond (v : Reading) (f : Fund) (t : Moment) (q : What) (a : Act)
    (governs : Bool) : Option (Nat × Nat) :=
  (result f t).bind fun z => if capacity z a then
    some (z.successor.units,outstanding z v f.i t q a governs) else none

theorem respond_iff (v f t q a g n d) :
    respond v f t q a g=some (n,d) ↔
    ∃ z, result f t=some z ∧ a.quantity≤z.successor.units ∧
      (a.category=.endorsement → z.terms.security=some a.key) ∧
      n=z.successor.units ∧ d=outstanding z v f.i t q a g := by
  simp only [respond,Option.bind_eq_some]
  constructor
  · rintro ⟨z,k,u⟩
    split at u
    · rename_i b
      simp only [capacity,decide_eq_true_eq] at b
      cases u
      exact ⟨z,k,b.1,b.2,rfl,rfl⟩
    · cases u
  · rintro ⟨z,k,h,j,rfl,rfl⟩
    exact ⟨z,k,if_pos (by rw [capacity,decide_eq_true_eq];exact ⟨h,j⟩)⟩

theorem independent (v : Reading) (f : Fund) (t : Moment) (q : What)
    (a : Act) (g : Bool) (ok : ∀ z, result f t=some z → capacity z a=true) :
    (respond v f t q a g).map Prod.fst=(result f t).map (fun z => z.successor.units) := by
  cases k : result f t with
  | none => simp [respond,k]
  | some z => simp [respond,k,ok _ k]

theorem attributed (v f t q a g n d) (ok : respond v f t q a g=some (n,d)) :
    n=f.paid.attributed ∧ a.quantity≤n ∧ d≤n := by
  obtain ⟨z,h,s,_,rfl,rfl⟩ := (respond_iff ..).mp ok
  refine ⟨(extent _ _ _ h).2.2.2.2.2.2.1,s,?_⟩
  unfold outstanding
  split <;> omega

def effective (v : View) (pledge : Bool) (p transferred : Nat) :=
  if pledge || decide (v=.perfect) then p else min p transferred
theorem statutory (v : View) (p transferred : Nat) :
    effective v true p transferred=p := by simp [effective]

structure Default where
  agreedDate : Option Moment
  ordinaryDue : Moment
  agreedConsequence : Option Nat
  provenNet : Nat
  caused : Bool
  deriving Repr, DecidableEq

def due (d : Default) (cut : Moment) (missing : Nat) :=
  if 0<missing ∧ (d.agreedDate.getD d.ordinaryDue).earlier cut=true then
    d.agreedConsequence.getD (if d.caused then d.provenNet else 0)
  else 0
theorem defaultLoss (d : Default) (cut : Moment) (m n : Nat) (p : 0<n)
    (a : d.agreedConsequence=none) :
    due d cut m=n ↔ 0<m ∧ (d.agreedDate.getD d.ordinaryDue).earlier cut=true ∧
      d.caused=true ∧ d.provenNet=n := by
  unfold due; rw [guard _ _ _ p]; simp only [a,Option.getD_none,guard _ _ _ p,and_assoc]

inductive Query where | unresolved | noTransfer | outside | ruled (output : Further) (docs security : Bool)
  deriving Repr, DecidableEq
def decideFile (f : Fund) (v : Exceptions.Reading) (xs : List Clause) (t : Moment)
    (c : Volume.Claim) (u : Parts) (e : Expense) :=
  if !bound f c u then Query.outside else
  match retains v f.i .title xs with
  | none => Query.unresolved
  | some false => .noTransfer
  | some true =>
    if [Issue.interest,Issue.loss,Issue.documents,Issue.security].any (fun q => (retains v f.i q xs).isNone)
    then .unresolved else
    match Exceptions.evaluate v xs f t u.breakdown e with
    | some (x,b) =>
      match retains v f.i .security xs with
      | some k => .ruled x b k
      | none => .unresolved
    | none => .outside

def draft (xs : List Clause) := decideFile large .literal xs whenPaid ⟨100,10,0,0,0⟩ ⟨100,10,0,0,0⟩ specific
def send (q : What) (n : Nat) : Act := ⟨1,2,if q=.own then 100 else 7,q,n,⟨3,1⟩⟩
def late : Default := ⟨none,⟨3,0⟩,none,5,true⟩
theorem trials :
    respond .forDebtor (credit 40) whenPaid .underlying (send .underlying 40) true=some (40,40) ∧
    respond .forDebtor (credit 40) ⟨3,1⟩ .underlying (send .underlying 40) true=some (40,0) ∧
    respond .forDebtor (credit 40) ⟨3,1⟩ .underlying (send .receipt 40) true=some (40,40) ∧
    respond .forDebtor (credit 40) ⟨3,1⟩ .own (send .receipt 40) true=some (40,0) ∧
    respond .printed1213 (credit 40) ⟨3,1⟩ .own (send .receipt 40) true=some (40,40) ∧
    respond .printed1213 (credit 40) ⟨3,1⟩ .underlying (send .receipt 40) true=some (40,0) ∧
    due late ⟨3,1⟩ 40=5 ∧ due {late with agreedDate:=some ⟨3,2⟩} ⟨3,1⟩ 40=0 ∧
    effective .perfect false 40 0=40 ∧ effective .constituteOther false 40 0=0 ∧
    check 3650 3600 0 true=some (3650,50,3650) ∧ check 0 3600 0 true=none ∧
    draft [pd .title]=.noTransfer ∧ draft [{pd .title with effective:=.unknown}]=.unresolved ∧
    draft [pd .interest]=.ruled ⟨0,2,whenPaid,0,3⟩ true true ∧
    draft [{pd .security with effective:=.unknown}]=.unresolved ∧
    draft [pd .security,{pd .security with suppress:=false}]=.unresolved ∧
    draft [pd .security]=.ruled ⟨0,2,whenPaid,110,3⟩ true false ∧
    draft [kp .security]=.ruled ⟨0,2,whenPaid,110,3⟩ true true ∧
    respond .forDebtor (credit 40) ⟨3,1⟩ .underlying (send .underlying 41) true=none ∧
    respond .forDebtor (credit 40) ⟨3,1⟩ .endorsement (send .endorsement 40) true=none ∧
    respond .forDebtor (credit 40) ⟨3,1⟩ .endorsement
      {send .endorsement 40 with key:=9} true=some (40,0) := by
  repeat' first | apply And.intro | decide
end Dogma.Personal.Papers

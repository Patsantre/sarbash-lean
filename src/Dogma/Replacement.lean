import Dogma.RefusalCases
set_option autoImplicit false
namespace Dogma.Redress.Replacement

inductive Title where | owner | economic | operational | rent | loan deriving Repr, DecidableEq
inductive Subject where
  | give (item : Key) (title : Title) (unique make : Bool)
  | service (k : Key) | task (k : Key) | other
  deriving Repr, DecidableEq

def target : Subject → Option Object
  | .give i _ _ _ => some (.thing i)
  | .task k => some (.work k)
  | .service k => some (.service k)
  | .other => none

def real : Title → Bool | .owner | .economic | .operational => true | _ => false

def firstGroup : Subject → Bool
  | .give _ r i _ => i && (r==Title.owner || r==Title.rent)
  | _ => false
def secondGroup (broad : Bool) : Subject → Bool
  | .give _ r _ m => m || (broad && !real r)
  | .task _ | .service _ => true
  | _ => false

def under397 : Subject → Bool
  | .give _ r _ m => m || !real r
  | .task _ | .service _ => true
  | _ => false
def under398 : Subject → Bool
  | .give _ r i _ => i && (real r || r==Title.rent)
  | _ => false

theorem overlapping (x) :
    (firstGroup x=true ∧ secondGroup true x=true ∧ secondGroup false x=false) ↔
    ∃ k, x=.give k .rent true false := by
  cases x with
  | give n t a b => cases t <;> cases a <;> cases b <;> simp [firstGroup,secondGroup,real]
  | _ => simp [firstGroup]

theorem transfer (x) : under398 x=true ↔
    ∃ n r m, x=.give n r true m ∧ (r=.owner ∨ r=.economic ∨ r=.operational ∨ r=.rent) := by
  constructor
  · cases x with
    | give n t a b =>
      intro h
      refine ⟨n,t,b,?_,?_⟩ <;> cases t <;> cases a <;> simp [under398,real] at h ⊢
    | _ => simp [under398]
  · rintro ⟨n,t,b,rfl,e⟩
    cases t <;> simp [under398,real] at e ⊢

theorem incompatible (x : Subject)
    (grant : under398 x=true) (bar : secondGroup true x=true) :
    ¬∃ result : Bool, (under398 x=true → result=true) ∧
     (secondGroup true x=true → result=false) := by
  rintro ⟨z,h,k⟩
  have p := h grant
  have q := k bar
  simp [p] at q

inductive Route where | self | hire (who : Person) deriving Repr, DecidableEq
inductive Ground where | statute | act | contract | nature deriving Repr, DecidableEq
inductive Term where | both | hiredOnly deriving Repr, DecidableEq
structure Proposal where
  key : Key
  deal : Deal
  debt : Key
  orderedBy : Person
  subject : Subject
  time : Moment
  way : Route
  banned : List Ground
  timely : Bool
  reasonablePrice : Bool
  deriving DecidableEq, Repr

def scope (v : Term) (b : Bond) (p : Proposal) :=
  match p.way with
  | .self => v==Term.hiredOnly || p.timely
  | .hire w => w != b.debtor && w != b.creditor && p.timely && p.reasonablePrice

def permit (v : Term) (a : Incident) (p : Proposal) (t : Moment) :=
  let b := a.debt
  a.kind==Breach.missing && b.conduct==Mode.doAct && p.orderedBy==b.creditor &&
    p.deal==b.deal && p.debt==b.key && target p.subject==some b.object &&
    under397 p.subject && p.time.inside a.event t && p.banned.isEmpty && scope v b p

def Can (v : Term) (a : Incident) (p : Proposal) (t : Moment) :=
  let b := a.debt
  a.kind=.missing ∧ b.conduct=.doAct ∧ p.orderedBy=b.creditor ∧
    p.deal=b.deal ∧ p.debt=b.key ∧ target p.subject=some b.object ∧
    under397 p.subject=true ∧ a.event.through p.time=true ∧ p.time.through t=true ∧
    p.banned=[] ∧
    ((p.way=.self ∧ (v=.hiredOnly ∨ p.timely=true)) ∨
      ∃ w, p.way=.hire w ∧ w≠b.debtor ∧ w≠b.creditor ∧ p.timely=true ∧ p.reasonablePrice=true)

theorem permit_iff (v a p t) : permit v a p t=true ↔ Can v a p t := by
  cases h : p.way <;> cases k : p.banned <;>
    simp [permit,Can,scope,h,k,Moment.inside,List.isEmpty,and_assoc]

structure Outlay where
  id : Key
  job : Key
  whose : Person
  incurred : Moment
  amount : Nat
  necessary : Nat
  saving : Nat
  deriving Repr, DecidableEq
def expense (p : Proposal) (x : Outlay) (t : Moment) :=
  if p.key=x.job ∧ x.whose=p.orderedBy ∧ x.incurred.inside p.time t=true
  then min x.necessary x.amount - x.saving else 0
theorem incurred (p x t n) (pos : 0<n) :
    expense p x t=n ↔ p.key=x.job ∧ x.whose=p.orderedBy ∧ p.time.through x.incurred=true ∧
      x.incurred.through t=true ∧ min x.necessary x.amount=x.saving+n := by
  unfold expense
  split
  · rename_i h
    obtain ⟨z,y,u⟩ := h
    simp [Moment.inside] at u
    simp [z,y,u];omega
  · rename_i h
    simp [Moment.inside] at h
    simp [Ne.symm (Nat.ne_of_gt pos)]
    intro f g k
    simp [h f g k]

end Dogma.Redress.Replacement

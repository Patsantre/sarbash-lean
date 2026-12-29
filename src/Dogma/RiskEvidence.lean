import Dogma.RiskOneLedger



set_option autoImplicit false
namespace Dogma.Indemnify.Dossier
inductive Source where
  | privatePerson
  | authority
  deriving Repr, DecidableEq
inductive Fact where
  | prohibition (code : Key) (operation : Key) (impossible : Evidence)
  | cannot (operation : Key) (established : Evidence)
  | demand (actor : Person) (origin : Source) (recipient : Person)
  | refusal (agency : Person) (company : Person)
  | external (code : Key)
  deriving Repr, DecidableEq

structure Report where
  deal : Deal
  caseId : Key
  target : Person
  date : Moment
  known : Moment
  fact : Fact
  deriving Repr, DecidableEq

def belongs (a : Agreement) (b : Bond) :=
  b.key==a.main && b.deal==a.contract && b.debtor != b.creditor &&
    ((b.debtor==a.group.obligor.person && b.creditor==a.group.claimant.person) ||
     (b.debtor==a.group.claimant.person && b.creditor==a.group.obligor.person))
def external (a : Agreement) (actor recipient : Person) :=
  actor != a.group.claimant.person && actor != a.group.obligor.person &&
    actor != recipient && recipient==a.target

def identifies (a : Agreement) (r : Fact) : Evidence :=
  match r,a.risk with
  | .prohibition k p _, .restriction z => Evidence.ofOption (some (k==z && p==a.main))
  | .prohibition _ p b, .impossibility | .cannot p b, .impossibility =>
      if p==a.main then b else .no
  | .demand x _ y,.suit z | .refusal x y,.tax z =>
      Evidence.ofOption (some (x==z && external a x y))


  | .demand ..,.other _ => .unknown
  | .external x,.other y => Evidence.ofOption (some (x==y))
  | _,_ => .no

theorem externalDemand (a x y z h) (r : a.risk=.suit z) :
    identifies a (.demand x h y)=.yes ↔
      x=z ∧ x≠a.group.claimant.person ∧ x≠a.group.obligor.person ∧ x≠y ∧ y=a.target := by
  have test (v : Bool) : Evidence.ofOption (some v)=.yes ↔ v=true := by cases v <;> decide
  simp only [identifies,r,test,external,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,and_assoc]

def stated (a : Agreement) (b : Bond) (i : Incident) (w : Window) (p : Report) :=
  belongs a b && p.deal==i.contract && p.caseId==i.key && p.target==i.target &&
  p.date==i.date && p.date.through p.known && p.known.through w.seen &&
  w.cut.through w.seen

theorem parties (a b i w p) : stated a b i w p=true ↔
    b.key=a.main ∧ b.deal=a.contract ∧ b.debtor≠b.creditor ∧
    ((b.debtor=a.group.obligor.person ∧ b.creditor=a.group.claimant.person) ∨
     (b.debtor=a.group.claimant.person ∧ b.creditor=a.group.obligor.person)) ∧
    p.deal=i.contract ∧ p.caseId=i.key ∧ p.target=i.target ∧
    p.date=i.date ∧ p.date.through p.known=true ∧ p.known.through w.seen=true ∧
    w.cut.through w.seen=true := by
  simp [stated,belongs,and_assoc]



def offer (v l w a b i p xs z) :=
  if stated a b i w p then
    match identifies a p.fact with
    | .yes => consolidated v l w a i xs z
    | .no => if oneLedger xs then some 0 else none
    | _ => none
  else none

theorem owing (v l w a b i p xs z n) (h : 0<n) :
    offer v l w a b i p xs z=some n ↔
    stated a b i w p=true ∧ identifies a p.fact=.yes ∧
      Many.Distinct (xs.map Loss.id) ∧ Many.Distinct (xs.map Loss.unit) ∧
      occurs v l a i w.cut=true ∧ amount w a i xs z=some n := by
  cases s : stated a b i w p <;> cases r : identifies a p.fact <;>
    simp [offer,r,s,consolidated_iff,positive _ _ _ _ _ _ _ _ h,
      Defects.if_result,Ne.symm (Nat.ne_of_gt h)]

theorem independent (v l w a b i p xs z n) (h : 0<n)
    (u : offer v l w a b i p xs z=some n) :
    (obligation a n).key≠b.key ∧ (obligation a n).source=b.key ∧
    (obligation a n).deal=b.deal ∧ a.ownValid=true ∧ i.causedByBreach=false ∧
    (obligation a n).debtor=a.group.obligor.person ∧
    (obligation a n).creditor=a.group.claimant.person := by
  obtain ⟨k,_,_,_,e,_⟩ := (owing _ _ _ _ _ _ _ _ _ _ h).mp u
  obtain ⟨key,deal,_⟩ := (parties ..).mp k
  obtain ⟨_,ok,_,diff,_,_,_,_,_,_,no⟩ := (event ..).mp e
  exact ⟨by simpa [obligation,key] using diff,key.symm,deal.symm,ok,no,rfl,rfl⟩

theorem separate (v l w a b i p xs z d) :
    offer v l w a b {i with separateBreach:=d} p xs z=offer v l w a b i p xs z := rfl
end Dogma.Indemnify.Dossier

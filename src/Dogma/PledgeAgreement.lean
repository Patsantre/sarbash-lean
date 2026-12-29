import Dogma.PledgeExpectation
set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 13000
namespace Dogma.Personal.Transfer.Collateral.Damage.Reliance

open Current.Ledger.Defense



structure Release where
  debt : Key
  deal : Key
  collateral : Key
  lender : Person
  owner : Person
  when_ : Moment
  assentK : Bool
  assentOwner : Bool
  otherConditions : Bool
  surety : Evidence
  deriving Repr, DecidableEq

def disposal (w : From) (i : Input) (r : Release) :=
  decide (Tender.Attached i w) && i.facts.event== .ended && i.facts.affectedByK &&
  r.debt==i.facts.b.key && r.deal==i.facts.b.deal && r.collateral==i.old.lien.id &&
  r.lender==i.facts.b.creditor && r.owner==i.old.lien.provider && r.when_==i.facts.changed &&
  r.assentK && r.assentOwner && r.otherConditions

def End (w : From) (i : Input) (r : Release) :=
  Tender.Attached i w ∧ i.facts.event=.ended ∧ i.facts.affectedByK=true ∧
  r.debt=i.facts.b.key ∧ r.deal=i.facts.b.deal ∧ r.collateral=i.old.lien.id ∧
  r.lender=i.facts.b.creditor ∧ r.owner=i.old.lien.provider ∧ r.when_=i.facts.changed ∧
  r.assentK=true ∧ r.assentOwner=true ∧ r.otherConditions=true

theorem end_iff (w i r) : disposal w i r=true ↔ End w i r := by
  simp [disposal,End,and_assoc]

theorem notNeeded (w i r) (k : Evidence) :
    disposal w i {r with surety:=k}=disposal w i r := by rfl

theorem distinct (w i r) (done : disposal w i r=true) :
    r.owner ≠ i.facts.p ∧ r.owner≠r.lender ∧
    r.assentOwner=true ∧ r.assentK=true ∧
    (r.owner=i.facts.b.debtor ∨ r.owner≠i.facts.b.debtor ∧ r.owner≠i.facts.p) := by
  obtain ⟨z,_,_,_,_,_,k,p,_,a,b,_⟩ := (end_iff ..).mp done
  obtain ⟨e,q,_,_,_,_,_,_,_,_,_,_,_,_,_,_,t,_⟩ := z
  obtain ⟨f,g⟩ := (other_iff ..).mp t
  rw [k,p,q,e]
  refine ⟨f,g,b,a,?_⟩
  by_cases j : i.old.lien.provider=i.file.payment.primary.b.debtor
  · exact .inl j
  · exact .inr ⟨j,f⟩



structure Amendment (α : Type) where
  instrument : Key
  debtor : Person
  creditor : Person
  surety : Person
  loan : Key
  deal : Key
  collateral : Key
  signature : Moment
  effective : Moment
  appliesToEnd : Bool
  appliesToDecline : Bool
  creditorAccepts : Bool
  suretyAccepts : Bool
  term : α
  deriving Repr, DecidableEq

variable {α : Type}
def matchesCase (x : Lost.Link) (a : Amendment α) :=
  a.debtor==x.b.debtor && a.creditor==x.b.creditor && a.surety==x.p &&
  a.loan==x.b.key && a.deal==x.b.deal && a.collateral==x.pledge && a.signature==x.signed &&
  x.signed.through a.effective && a.effective.earlier x.changed &&
  x.event != .market && (if x.event=.ended then a.appliesToEnd else a.appliesToDecline) &&
  a.creditorAccepts && a.suretyAccepts

def Applies (x : Lost.Link) (a : Amendment α) :=
  a.debtor=x.b.debtor ∧ a.creditor=x.b.creditor ∧ a.surety=x.p ∧
  a.loan=x.b.key ∧ a.deal=x.b.deal ∧ a.collateral=x.pledge ∧ a.signature=x.signed ∧
  x.signed.through a.effective=true ∧ a.effective.earlier x.changed=true ∧
  x.event ≠ .market ∧ (if x.event=.ended then a.appliesToEnd else a.appliesToDecline)=true ∧
  a.creditorAccepts=true ∧ a.suretyAccepts=true

theorem applies_iff (x : Lost.Link) (a : Amendment α) :
    matchesCase x a=true ↔ Applies x a := by simp [matchesCase,Applies,and_assoc]

inductive Effect (α : Type) where
  | ordinary | void | agreed (term : α)
  deriving DecidableEq, Repr

def protectedBy (l : Lost.Reading) (x : Lost.Link) :=
  x.citizen && x.event != .market && (decide (x.event=.ended) || l.citizenForDecline)

def effect (l : Lost.Reading) (x : Lost.Link) (a : Option (Amendment α)) :=
  match a with
  | none => Effect.ordinary
  | some k =>
    if matchesCase x k then
      if protectedBy l x then .void else .agreed k.term
    else .ordinary

theorem noMarket (l x) (a : Option (Amendment α)) (h : x.event=.market) :
    effect l x a=.ordinary ∧ protectedBy l x=false := by
  cases a <;> simp [effect,matchesCase,protectedBy,h]

theorem void_iff (l x) (a : Option (Amendment α)) :
    effect l x a=.void ↔ (∃ k, a=some k ∧ Applies x k) ∧
      x.citizen=true ∧ (x.event=.ended ∨ l.citizenForDecline=true) := by
  cases a with
  | none => simp [effect]
  | some k =>
    by_cases h : x.event=.market
    · simp [effect,matchesCase,Applies,h]
    cases m : matchesCase x k <;>
      simp [effect,m,←applies_iff,protectedBy,h,and_assoc]
    by_cases e : x.event=.ended <;> simp [e]

theorem agreed_iff (l x) (a : Option (Amendment α)) (t : α) :
    effect l x a=.agreed t ↔
      (∃ k, a=some k ∧ Applies x k ∧ k.term=t) ∧
      (x.citizen=false ∨ x.event≠.ended ∧ l.citizenForDecline=false) := by
  cases a with
  | none => simp [effect]
  | some k =>
    by_cases h : x.event=.market
    · simp [effect,matchesCase,Applies,h]
    cases m : matchesCase x k <;> simp [effect,m,←applies_iff,protectedBy,h]
    by_cases z : x.event=.ended <;> cases x.citizen <;>
      cases l.citizenForDecline <;> simp [z]

theorem allTerms (l x) (a : Amendment α) (h : Applies x a) (c : x.citizen=true)
    (e : x.event=.ended) : effect l x (some a)=.void :=
  (void_iff ..).mpr ⟨⟨a,rfl,h⟩,c,.inl e⟩

end Dogma.Personal.Transfer.Collateral.Damage.Reliance

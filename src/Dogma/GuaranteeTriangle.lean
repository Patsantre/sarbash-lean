import Dogma.GuaranteeArithmetic



set_option autoImplicit false
namespace Dogma.Guarantee

abbrev Asset := Obligations.IndependentGuarantee.Subject Key
inductive Nomination where | applicant | issuer deriving Repr, DecidableEq
structure Parties where
  principal : Person
  named : Person
  guarantor : Person
  deriving DecidableEq, Repr
structure Undertaking where
  id : Key
  parties : Parties
  secured : Key
  object : Asset
  quantity : Price
  issued : Moment
  trigger : Key
  last : Nat
  deriving DecidableEq
structure Order where
  promise : Key
  debt : Key
  byWhom : Person
  toWhom : Person
  before : Moment
  principalChoice : Person
  issuerChoice : Person
  contract : Deal
def nominee (v : Nomination) (r : Order) :=
  match v with | .applicant => r.principalChoice | .issuer => r.issuerChoice

def three (p : Parties) :=
  p.principal != p.named && p.principal != p.guarantor && p.guarantor != p.named

def issue (v : Nomination) (g : Undertaking) (a : Bond) (r : Order) :=
  three g.parties && r.promise==g.id && r.debt==g.secured && a.key==g.secured && a.deal==r.contract &&
    a.debtor==g.parties.principal && a.creditor==g.parties.named &&
    r.byWhom==g.parties.principal && r.toWhom==g.parties.guarantor &&
    r.before.through g.issued && nominee v r == g.parties.named

theorem links (v g a r) : issue v g a r=true ↔
    g.parties.principal≠g.parties.named ∧ g.parties.principal≠g.parties.guarantor ∧
    g.parties.guarantor≠g.parties.named ∧ r.promise=g.id ∧ r.debt=g.secured ∧
    a.key=g.secured ∧ a.deal=r.contract ∧ a.debtor=g.parties.principal ∧ a.creditor=g.parties.named ∧
    r.byWhom=g.parties.principal ∧ r.toWhom=g.parties.guarantor ∧
    r.before.through g.issued=true ∧ nominee v r=g.parties.named := by
  simp only [issue,three,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc]

structure Demand where
  promise : Key
  byWhom : Person
  toWhom : Person
  object : Asset
  event : Key
  amount : Nat
def called (g : Undertaking) (x : Demand) :=
  x.promise==g.id && x.byWhom==g.parties.named && x.toWhom==g.parties.guarantor &&
    x.object==g.object && x.event==g.trigger && decide (0 < x.amount)
theorem called_iff (g x) : called g x=true ↔
    x.promise=g.id ∧ x.byWhom=g.parties.named ∧ x.toWhom=g.parties.guarantor ∧
    x.object=g.object ∧ x.event=g.trigger ∧ 0 < x.amount := by
  simp [called,and_assoc]

structure Advance where
  debt : Bond
  paid : Nat
  givenBack : Nat
  valid : Bool

def exposed (v : Nomination) (g : Undertaking) (a : Advance) (r : Order) :=
  issue v g a.debt r && decide (a.givenBack < a.paid)
theorem advance_iff (v g a r) : exposed v g a r=true ↔
    issue v g a.debt r=true ∧ a.givenBack < a.paid := by simp [exposed]
theorem independent (v g a r valid) :
    exposed v g {a with valid:=valid} r = exposed v g a r := rfl

inductive Aspect where | writing | supply | interest | notification deriving Repr, DecidableEq
inductive Route where | ordinary | adapt | mismatch deriving Repr, DecidableEq

def applies (promised asked : Asset) (rule : Aspect) (compatible : Aspect → Bool) :=
  if asked != promised then Route.mismatch else
  match promised with
  | .money _ => .ordinary
  | _ => if compatible rule then .ordinary else .adapt

theorem compatible_iff (a x r v) : applies a x r v = .ordinary ↔
    x=a ∧ ((∃ k, a=Obligations.IndependentGuarantee.Subject.money k) ∨ v r=true) := by
  by_cases h : x=a
  · subst x
    cases a <;> simp [applies] <;> split <;> simp_all
  · simp [applies,h]

def builder : Bond := ⟨11,7,7,.agreement,2,1,.doAct,.money 1,100⟩
def bank : Undertaking := ⟨5,⟨2,1,3⟩,11,.money 1,fixed,⟨1,2⟩,14,20⟩
def bank400 : Undertaking := {bank with quantity:=.fixed 400}
def silent : Feed := fun _ _ => none
def order : Order := ⟨5,11,2,3,⟨1,1⟩,1,1,7⟩
def bill : Demand := ⟨5,1,3,.money 1,14,100⟩
def proceeds (valid : Bool) (r : Nat) : Advance := ⟨builder,100,r,valid⟩

theorem advance :
    exposed .applicant bank (proceeds true 0) order=true ∧
    exposed .applicant bank (proceeds false 0) order=true ∧
    exposed .applicant bank (proceeds true 100) order=false ∧
    exposed .applicant bank (proceeds true 0) {order with debt:=12}=false ∧
    called bank bill=true ∧ called bank {bill with event:=17}=false ∧
    called bank {bill with byWhom:=2}=false ∧ called bank {bill with toWhom:=4}=false ∧
    called bank {bill with promise:=7}=false := by
  repeat' first | apply And.intro | rfl

theorem pronoun :
    let r := {order with issuerChoice:=4}
    issue .applicant bank builder r=true ∧ issue .issuer bank builder r=false ∧
    issue .issuer {bank with parties:=⟨2,4,3⟩} {builder with creditor:=4} r=true ∧
    issue .applicant {bank with parties:=⟨2,4,3⟩} {builder with creditor:=4} r=false ∧
    called bank {bill with byWhom:=4}=false := by
  repeat' first | apply And.intro | rfl

def shares (a : Nat) : Asset :=
  match a with | 0 => .money 1 | 1 => .genericGoods 1 | 2 => .shares 1 | _ => .bonds 1
def nonCash (a : Nat) (same ordinary : Bool) :=
  match applies (shares a) (if same then shares a else .money 1) .supply (fun _ => ordinary) with
  | .ordinary => [1,a,400]
  | .adapt => [2,a,0]
  | .mismatch => [3,a,0]

theorem security :
    let g := {bank with object:=.bonds 1,quantity:=.fixed 10}
    let v := fun a => a == Aspect.writing || a == Aspect.notification
    applies g.object (.bonds 1) .writing v=.ordinary ∧
    applies g.object (.bonds 1) .interest v=.adapt ∧
    applies g.object (.bonds 2) .writing v=.mismatch ∧
    called g {bill with object:=.bonds 1,amount:=10}=true ∧
    called g {bill with object:=.money 1,amount:=10}=false := by
  repeat' first | apply And.intro | rfl

def moneyFor (o : Object) (u : Asset) :=
  match o with | .money c => u == Obligations.IndependentGuarantee.Subject.money c | _ => false
theorem money_iff (o u) : moneyFor o u=true ↔ ∃ c, o=Object.money c ∧ u=Obligations.IndependentGuarantee.Subject.money c := by
  cases o <;> simp [moneyFor]



def triggered (v : Nomination) (g : Undertaking) (a : Advance) (r : Order)
    (x : Demand) (event : Key) (feed : Feed) (t : Moment) :=
  exposed v g a r && called g x && x.event == event && a.givenBack == 0 &&
    x.amount == a.paid && a.debt.conduct == Mode.doAct && a.debt.units == a.paid &&
    moneyFor a.debt.object g.object &&
    g.issued.through t && decide (t.day ≤ g.last) &&
    Settlement.resolve feed t.day g.quantity == some a.paid

theorem return_iff (v g a r x k f t) : triggered v g a r x k f t=true ↔
    issue v g a.debt r=true ∧ a.givenBack < a.paid ∧ called g x=true ∧
    x.event=k ∧ a.givenBack=0 ∧ x.amount=a.paid ∧ a.debt.conduct=Mode.doAct ∧ a.debt.units=a.paid ∧
    (∃ c, a.debt.object=Object.money c ∧ g.object=Obligations.IndependentGuarantee.Subject.money c) ∧ g.issued.through t=true ∧ t.day ≤ g.last ∧
    Settlement.Calculates f t.day g.quantity a.paid := by
  simp only [triggered,Bool.and_eq_true,beq_iff_eq,advance_iff,decide_eq_true_eq,
    money_iff,Settlement.calculates,and_assoc]

theorem mismatch :
    let z := fun g a x => triggered .applicant g a order x 14 silent ⟨9,1⟩
    z bank (proceeds true 0) bill=true ∧ z bank (proceeds false 0) bill=true ∧
    z {bank with trigger:=999} (proceeds true 0) bill=false ∧
    z {bank with trigger:=999} (proceeds true 0) {bill with event:=999}=false ∧
    z bank {proceeds true 0 with debt:={builder with conduct:=.abstain}} bill=false ∧
    z bank {proceeds true 0 with debt:={builder with units:=1}} bill=false ∧
    z bank {proceeds true 0 with debt:={builder with deal:=999}} bill=false ∧
    z bank (proceeds true 1) bill=false ∧ z bank400 (proceeds true 0) bill=false := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee

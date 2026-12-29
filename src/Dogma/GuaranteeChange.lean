import Dogma.GuaranteeAutonomy
set_option autoImplicit false
namespace Dogma.Guarantee.Revision

inductive Power where | withdraw | decrease | amount | all deriving DecidableEq, Repr
inductive Format where | writing | oral | channel (id : Key) deriving DecidableEq, Repr
inductive Medium where | paper | electronic | speech | designated (id : Key) deriving DecidableEq, Repr
inductive Method where | replacement | addition | other deriving DecidableEq, Repr
inductive Change where | cancel | set (n : Nat) deriving DecidableEq, Repr
structure Proposal where
  key : Key
  doc : Key
  byWhom : Person
  toWhom : Person
  action : Change
  delivered : Moment
  mode : Medium
  how : Method
structure Authority where
  powers : List Power
  conditional : Option Key
  form : Option Format
  approval : Bool

def permits (old : Nat) (a : Change) (p : Power) :=
  match p,a with
  | .all,_ | .withdraw,.cancel | .amount,.set _ => true
  | .decrease,.set n => decide (n < old)
  | _,_ => false

def format (a : Authority) (p : Proposal) :=
  match a.form.getD .writing,p.mode with
  | .writing,.paper | .writing,.electronic | .writing,.designated _ | .oral,.speech => true
  | .channel i,.designated j => i==j
  | _,_ => false

def authorized (g : Undertaking) (p : Proposal) (a : Authority) (old : Nat) (events : List Key) :=
  p.doc==g.id && p.byWhom==g.parties.guarantor && p.toWhom==g.parties.named &&
    g.issued.through p.delivered && decide (p.delivered.day ≤ g.last) &&
    Settlement.resolve silent p.delivered.day g.quantity == some old && a.powers.any (permits old p.action) &&
    a.conditional.all (fun k => decide (k ∈ events))

structure Consent where
  proposal : Key
  signer : Person
  to : Person
  sent : Moment
  received : Moment

inductive Clock where | receipt | dispatch deriving Repr, DecidableEq
def effective (v : Clock) (c : Consent) := if v == Clock.receipt then c.received else c.sent

def accepted (g : Undertaking) (p : Proposal) (v : Clock) (cut : Moment) (c : Consent) :=
  c.proposal==p.key && c.signer==g.parties.named && c.to==g.parties.guarantor &&
    p.delivered.earlier c.sent && c.sent.through c.received && (effective v c).through cut &&
    decide ((effective v c).day ≤ g.last)

inductive Decision where | unauthorized | wrongForm | pending | granted deriving Repr, DecidableEq
def decideChange (g : Undertaking) (p : Proposal) (a : Authority) (old : Nat)
    (events : List Key) (cs : List Consent) (cut : Moment) (v := Clock.receipt) :=
  if !authorized g p a old events then Decision.unauthorized
  else if !format a p then .wrongForm
  else if p.delivered.through cut && (!a.approval || cs.any (accepted g p v cut)) then .granted
  else .pending

theorem power_iff (g p a old events) : authorized g p a old events=true ↔
    p.doc=g.id ∧ p.byWhom=g.parties.guarantor ∧ p.toWhom=g.parties.named ∧
    g.issued.through p.delivered=true ∧ p.delivered.day ≤ g.last ∧
    Settlement.Calculates silent p.delivered.day g.quantity old ∧ (∃ x ∈ a.powers, permits old p.action x=true) ∧
    ∀ k, a.conditional=some k → k ∈ events := by
  cases h : a.conditional <;> simp [authorized,h,Settlement.calculates,List.any_eq_true,Option.all,and_assoc]
theorem approval_iff (g p a old events cs cut v) :
    decideChange g p a old events cs cut v=.granted ↔
      authorized g p a old events=true ∧ format a p=true ∧ p.delivered.through cut=true ∧
      (a.approval=false ∨ ∃ c ∈ cs, c.proposal=p.key ∧ c.signer=g.parties.named ∧
        c.to=g.parties.guarantor ∧ p.delivered.earlier c.sent=true ∧ c.sent.through c.received=true ∧
        (effective v c).through cut=true ∧ (effective v c).day ≤ g.last) := by
  cases u : authorized g p a old events <;> cases f : format a p <;>
    cases w : a.approval <;> simp [decideChange,u,f,w,accepted,List.any_eq_true,and_assoc]

theorem paper (g p a old events cs cut v method) :
    decideChange g {p with how:=method} a old events cs cut v =
      decideChange g p a old events cs cut v := rfl

def withdrawal : Proposal := ⟨8,5,3,1,.cancel,⟨13,2⟩,.paper,.replacement⟩
def terms : Authority := ⟨[.withdraw],some 9,none,true⟩
def letter : Consent := ⟨8,1,3,⟨13,3⟩,⟨14,2⟩⟩
def result (p : Proposal) (r : Authority) (es : List Key) (cs : List Consent)
    (t : Moment) (clock:=Clock.receipt) := decideChange bank400 p r 400 es cs t clock

theorem court :
    result withdrawal terms [] [letter] ⟨15,1⟩=.unauthorized ∧
    result withdrawal {terms with powers:=[.amount]} [9] [letter] ⟨15,1⟩=.unauthorized ∧
    result {withdrawal with mode:=.speech} terms [9] [letter] ⟨15,1⟩=.wrongForm ∧
    result withdrawal terms [9] [letter] ⟨14,1⟩=.pending ∧
    result withdrawal terms [9] [letter] ⟨14,1⟩ .dispatch=.granted ∧
    result withdrawal terms [9] [letter] ⟨14,2⟩=.granted ∧
    result withdrawal terms [9] [{letter with proposal:=9}] ⟨14,2⟩=.pending ∧
    result {withdrawal with action:=.set 300,how:=.addition} {terms with powers:=[.decrease]}
      [9] [letter] ⟨14,2⟩=.granted ∧
    result {withdrawal with action:=.set 500} {terms with powers:=[.decrease]}
      [9] [letter] ⟨14,2⟩=.unauthorized := by
  repeat' first | apply And.intro | rfl

def code : Decision → Nat | .unauthorized => 0 | .wrongForm => 1 | .pending => 2 | .granted => 3
def proposal (via : Nat) :=
  {withdrawal with mode:=if via=0 then .speech else if via=1 then .paper else .electronic}
def prior (power via : Nat) :=
  let r := {terms with approval:=false, powers:=if power=0 then [] else if power=1 then [.withdraw] else [.amount]}
  let z := result (proposal via) r [9] [] ⟨13,2⟩
  [code z,(z != Decision.granted).toNat,if z == Decision.granted then 0 else 400]
def priorForm (clause via needs : Nat) :=
  let f := match clause with | 0 => none | 1 => some Format.writing | 2 => some .oral | _ => some (.channel 11)
  let r := {terms with form:=f,approval:=needs==1}
  let z := result (proposal via) r [9] [] ⟨13,2⟩
  [code z,(z != Decision.granted).toNat]



def assessed (g : Undertaking) (feed : Feed) (p : Proposal) (a : Authority)
    (events : List Key) (cs : List Consent) (cut : Moment) (v : Clock) :=
  (Settlement.resolve feed p.delivered.day g.quantity).map fun old =>
    (old,decideChange {g with quantity:=.fixed old} p a old events cs cut v)

theorem assessed_iff (g f p a es cs cut v old z) :
    assessed g f p a es cs cut v=some (old,z) ↔
    Settlement.Calculates f p.delivered.day g.quantity old ∧
    decideChange {g with quantity:=.fixed old} p a old es cs cut v=z := by
  simp [assessed,Option.map_eq_some',Settlement.calculates]
  exact ⟨fun ⟨x,h,e,vx⟩ => by subst x; exact ⟨h,vx⟩,
    fun ⟨h,vx⟩ => ⟨old,h,rfl,vx⟩⟩

theorem closing (g p a old es cs t v)
    (h : decideChange g p a old es cs t v=.granted) :
    p.delivered.day ≤ g.last ∧ Settlement.Calculates silent p.delivered.day g.quantity old ∧
      (a.approval=true → ∃ c ∈ cs, c.proposal=p.key ∧ (effective v c).day ≤ g.last) := by
  obtain ⟨power,_,_,consent⟩ := (approval_iff ..).mp h
  obtain ⟨_,_,_,_,day,amount,_⟩ := (power_iff ..).mp power
  refine ⟨day,amount,fun req => ?_⟩
  rcases consent with none | ⟨c,mem,k,_,_,_,_,_,within⟩
  · simp [req] at none
  · exact ⟨c,mem,k,within⟩

theorem twoMethods :
    let s := fun h => {withdrawal with action:=.set 300,how:=h}
    let a := {terms with powers:=[.decrease]}
    (s .replacement).how ≠ (s .addition).how ∧
    result (s .replacement) a [9] [letter] ⟨14,2⟩=.granted ∧
    result (s .addition) a [9] [letter] ⟨14,2⟩=.granted ∧
    result (s .addition) terms [9] [letter] ⟨14,2⟩=.unauthorized := by decide

theorem correction :
    let p := {withdrawal with action:=.set 300}
    let r := {terms with powers:=[.decrease]}
    let t : Moment := ⟨21,4⟩
    let late := {letter with sent:=⟨20,2⟩,received:=⟨21,2⟩}
    let market := {bank with quantity:=.observed 7}
    decideChange bank p r 400 [9] [letter] t=.unauthorized ∧
    decideChange bank p r 100 [9] [letter] t=.unauthorized ∧
    decideChange bank400 p r 400 [9] [letter] t=.granted ∧
    result {withdrawal with delivered:=⟨21,1⟩} {terms with approval:=false} [9] [] t=.unauthorized ∧
    result withdrawal terms [9] [late] t=.pending ∧
    result withdrawal terms [9] [late] t .dispatch=.granted ∧
    assessed market silent p r [9] [letter] t .receipt=none ∧
    assessed market (record true 13 301) p r [9] [letter] t .receipt=some (301,.granted) ∧
    assessed market (record true 13 300) p r [9] [letter] t .receipt=some (300,.unauthorized) := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Revision

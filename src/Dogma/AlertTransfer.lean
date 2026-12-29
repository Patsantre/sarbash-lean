import Dogma.AlertTests
import Dogma.PapersBound

set_option autoImplicit false
namespace Dogma.Personal.Alert
open Transfer Exceptions



def atPayment (f : File) :=
  let u := f.p.suit.bind fun s => if s.2.earlier f.stop then some s else none
  {f with p:={f.p with suit:=u}}

def linked (f : File) (a : Fund) :=
  let b := f.p.obligation
  b.effective && b.opened.through f.p.called && b.opened.day==a.i.effectiveFrom &&
    b.bound==min a.primary.b.units (remaining a) &&
    a.i.activeOn f.p.called.day &&
    ((b.basis==.security false && a.i.route==.solidary) ||
      (b.basis==.security true && a.i.route==.subsidiary)) &&
    EventKeys.distinct (Secondary.Warning.ids f.p a.paid.delivery f.letters f.joined)

theorem linked_iff (f a) : linked f a=true ↔
    f.p.obligation.effective=true ∧ f.p.obligation.opened.through f.p.called=true ∧
    f.p.obligation.opened.day=a.i.effectiveFrom ∧
    f.p.obligation.bound=min a.primary.b.units (remaining a) ∧
    a.i.activeOn f.p.called.day=true ∧
    ((f.p.obligation.basis=.security false ∧ a.i.route=.solidary) ∨
     (f.p.obligation.basis=.security true ∧ a.i.route=.subsidiary)) ∧
    EventKeys.Unique (Secondary.Warning.ids f.p a.paid.delivery f.letters f.joined) := by
  simp [linked,EventKeys.distinct_iff,and_assoc]

def matchesDebt (f : File) (a : Fund) (z : Result) (claim : Bond) :=
  f.p.obligation.debt==a.primary.b && f.p.obligation.additional==a.i.surety &&
  f.stop==z.date && claim==z.successor && f.p.called.earlier f.stop &&
  f.p.suit.all (fun u => f.p.called.through u.2 && u.2.earlier f.stop) &&
  decide (0<z.successor.units ∧ z.successor.units ≤ f.p.amount) && linked f a



def distinctFile (f : File) (a : Fund) :=
  EventKeys.distinct (Secondary.Warning.ids f.p a.paid.delivery f.letters f.joined)

def oppose (v : Subject) (w : Basis) (r : Consequence) (f : File) (d : Defect)
    (a : Fund) (b : Volume.Claim) (p : Papers.Parts) (law : Reading) (rules : List Clause)
    (claim : Bond) (t : Moment) :=
  if distinctFile f a && Papers.bound a b p && retains law a.i .title rules==some true then
    (result a t).bind fun z => if matchesDebt (atPayment f) a z claim then some (lost v w r (atPayment f) d true)
      else none
  else none

theorem oppose_iff (v w r f d a b p law rules claim t x) :
    oppose v w r f d a b p law rules claim t=some x ↔
      distinctFile f a=true ∧ Papers.bound a b p=true ∧ retains law a.i .title rules=some true ∧
      (∃ z, result a t=some z ∧ matchesDebt (atPayment f) a z claim=true) ∧
      x=lost v w r (atPayment f) d true := by
  cases e : result a t with
  | none => simp [oppose,e]
  | some z =>
    cases h : matchesDebt (atPayment f) a z claim <;>
      simp [oppose,e,h,and_assoc,eq_comm (a:=x) (b:=lost v w r (atPayment f) d true)]

theorem afterPayment (v w r f d a b p law rules claim t x)
    (h : oppose v w r f d a b p law rules claim t=some x) :
    f.stop.through t=true ∧ claim.creditor=f.p.obligation.additional ∧
    claim.debtor=f.p.obligation.debt.debtor ∧ claim.units=a.paid.attributed := by
  obtain ⟨_,_,_,⟨z,u,hz⟩,_⟩ := (oppose_iff ..).mp h
  have e := extent _ _ _ u
  have k := (title ..).mp u
  simp only [matchesDebt,Bool.and_eq_true,beq_iff_eq,and_assoc] at hz
  obtain ⟨same,person,moment,rfl,_⟩ := hz
  change f.p.obligation.debt=_ at same
  change f.p.obligation.additional=_ at person
  change f.stop=_ at moment
  rw [moment,e.2.2.2.2.2.1,person,same]
  refine ⟨k.1.2.2.2.2.2.2.1,e.2.2.2.1,?_,e.2.2.2.2.2.2.1⟩
  exact e.2.2.1.trans (((selected ..).mp k.1.2.1).1.symm)

theorem laterSuit (v w r) (f : File) (d a b p law rules claim t j) (u : Moment) (after : u.earlier f.stop=false)
    (ok : distinctFile {f with p:={f.p with suit:=some (j,u)}} a=true)
    (base : distinctFile {f with p:={f.p with suit:=none}} a=true) :
    oppose v w r {f with p:={f.p with suit:=some (j,u)}} d a b p law rules claim t =
    oppose v w r {f with p:={f.p with suit:=none}} d a b p law rules claim t := by
  simp [oppose,ok,base,atPayment,Option.bind,after]

theorem oneIssue (v w f d a b p law rules claim t) :
    oppose v w .each f d a b p law rules claim t=some true ↔
      distinctFile f a=true ∧ Papers.bound a b p=true ∧ retains law a.i .title rules=some true ∧
      (∃ z, result a t=some z ∧ matchesDebt (atPayment f) a z claim=true) ∧
      f.agreement=false ∧ due w (atPayment f) d=true ∧
      ¬ (returned (atPayment f) d.available d.id f.told=true ∧
        ∀ e ∈ f.proof, needed v (atPayment f) d e=true →
          returned (atPayment f) e.available e.id f.sent=true) := by
  rw [oppose_iff]
  simp only [eq_comm (a:=true) (b:=lost ..),excluded,true_and,not_false_eq_true,
    Bool.eq_false_iff,ne_eq,complete]
  simp [atPayment]

namespace Against
def byCase (j : Key) (n : Key) := {report n with matter:=j}
def atSuit : File := {given with
  letters:=[],joined:=[Secondary.Warning.Trials.summoned],
  told:=[byCase 23 1,byCase 23 2],sent:=[byCase 23 21,byCase 23 22]}
def loses (x : File) := lost .objection .lawsuit .each x first true

theorem references :
    loses atSuit=false ∧
    loses {atSuit with told:=[byCase 24 1]}=true ∧
    loses {atSuit with sent:=[byCase 24 21]}=true ∧
    loses {atSuit with sent:=[byCase 22 21]}=false ∧
    loses {atSuit with told:=[{byCase 23 1 with received:=⟨14,1⟩}]}=true ∧
    loses {atSuit with told:=[{byCase 23 1 with received:=⟨14,2⟩}]}=false ∧
    loses {atSuit with told:=[],joined:=[]}=false := by decide

def lack : Defect := ⟨1,⟨1,0⟩⟩
def book : File :=
  ⟨⟨⟨loan 7 100,2,100,⟨1,0⟩,.security false,true⟩,22,⟨1,1⟩,100,some (23,⟨1,2⟩)⟩,
    ⟨2,1⟩,[],[⟨31,11,⟨1,3⟩,⟨2,0,23⟩⟩],[lack],[],[],[],false⟩
def called := {loan 7 40 with creditor:=2}
def excludedAfter (f : File) (c := called) (t := Moment.mk 3 1) :=
  oppose .objection .lawsuit .each f lack (credit 40) ⟨100,0,0,0,0⟩
    ⟨40,0,0,0,0⟩ .literal [] c t
def paper (n : Key) := {book with letters:=[⟨32,11,⟨1,3⟩,⟨2,0,n⟩⟩],joined:=[]}
def subsequent (s : Moment) := {paper 22 with p:={book.p with suit:=some (23,s)}}
def opposeClaim (f : File) (a := credit 40) :=
  oppose .objection .claim .each f lack a ⟨100,0,0,0,0⟩
    ⟨40,0,0,0,0⟩ .literal [] called ⟨3,1⟩

def substitute (b : Secondary.Relation) := {book with p:={book.p with obligation:=b}}
def original := book.p.obligation

theorem related :
    opposeClaim (substitute {original with bound:=0})=none ∧
    opposeClaim (substitute {original with bound:=99})=none ∧
    opposeClaim (substitute {original with effective:=false})=none ∧
    opposeClaim (substitute {original with opened:=⟨2,2⟩})=none ∧
    opposeClaim (substitute {original with opened:=⟨1,2⟩})=none ∧
    opposeClaim (substitute {original with basis:=.contract})=none ∧
    opposeClaim (substitute {original with basis:=.security true})=none ∧
    opposeClaim (substitute {original with basis:=.security true})
      {credit 40 with i:={bank with route:=.subsidiary}}=some true ∧
    opposeClaim book {credit 40 with i:={bank with activeOn:=fun d => d==2}}=none ∧
    opposeClaim {book with p:={book.p with callId:=5}}=none ∧
    opposeClaim (subsequent ⟨2,1⟩)=some true ∧
    opposeClaim (subsequent ⟨2,2⟩)=some true ∧
    opposeClaim (subsequent ⟨5,1⟩)=some true ∧
    excludedAfter (subsequent ⟨5,1⟩)=some false ∧
    excludedAfter (paper 23)=some true ∧
    excludedAfter (paper 24)=some false := by
  repeat' first | apply And.intro | rfl

theorem dates :
    excludedAfter book=some true ∧ excludedAfter book called ⟨2,0⟩=none ∧
    excludedAfter book {called with key:=8}=none ∧
    excludedAfter {book with stop:=⟨2,2⟩}=none ∧
    excludedAfter {book with told:=[⟨0,2,23,1,⟨2,0⟩⟩]}=some false ∧
    excludedAfter {book with told:=[⟨0,2,23,1,⟨2,1⟩⟩]}=some true := by
  repeat' first | apply And.intro | rfl
end Against
end Dogma.Personal.Alert

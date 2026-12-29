import Dogma.CompetingCreditors
import Dogma.ThirdExpense
import Dogma.CessionBundle
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
namespace Dogma.Competition.Book
open Replacement Cession.Bundle
open Cession.Bundle (take)



def statuteHolds (t : Term) := t.law==some Rule.retain
def agreementHolds (t : Term) :=
  t.valid && t.contract==some Rule.retain && t.law != some Rule.convey

def grounds (l : Limits) (t : Term) :=
  (l.lawKeepsSecurity == statuteHolds t) && (l.agreementKeepsSecurity == agreementHolds t)

theorem grounds_iff (l t) : grounds l t=true ↔
    l.lawKeepsSecurity=statuteHolds t ∧ l.agreementKeepsSecurity=agreementHolds t := by
  simp [grounds]

def verified (f : Facts) (l : Limits) (x : Attributes) (s : Satellite) :=
  x.security==some s.term.key && secures s.kind && present (Cession.Third.move f f.act.uid) s &&
  Cession.Bundle.take .together s.term==(related l x).isSome && grounds l s.term

def usingSecurity (v : Priority) (f : Facts) (r : Replacement.Reading)
    (l : Limits) (x : Attributes) (s : Satellite) (funds : Nat) :=
  if verified f l x s then
    s.amount.toList.bind (fun cap => onRights v f r l x cap funds)
  else []

theorem assessed (v f r l x s funds b) :
    b ∈ usingSecurity v f r l x s funds ↔
      x.security=some s.term.key ∧ secures s.kind=true ∧
      Attached (Cession.Third.move f f.act.uid) s ∧
      Cession.Bundle.take .together s.term=(related l x).isSome ∧ grounds l s.term=true ∧
      ∃ cap p, s.amount=some cap ∧ cleared r f l x=some p ∧
        Fits v ⟨p.remaining,p.acquired.units⟩ p.terms.security.isSome cap funds b := by
  have ys : b ∈ usingSecurity v f r l x s funds ↔ verified f l x s=true ∧
      ∃ cap, s.amount=some cap ∧ b ∈ onRights v f r l x cap funds := by
    cases h : verified f l x s <;> cases q : s.amount <;> simp [usingSecurity,h,q,Option.toList]
  rw [ys]
  simp only [verified,Bool.and_eq_true,beq_iff_eq,present_iff,tied,and_assoc]
  refine and_congr_right fun k => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [k,Option.isSome_some,if_true]
  constructor
  · rintro ⟨n,a,p,w,m⟩; exact ⟨n,p,a,w,m⟩
  · rintro ⟨n,p,a,w,m⟩; exact ⟨n,a,p,w,m⟩

theorem otherAsset (v f r l x s funds b) (h : b ∈ usingSecurity v f r l x s funds) :
    s.term.key≠f.bond.key ∧ x.interestTerms≠some s.term.key ∧
    s.primaryKey=f.bond.key ∧ s.deal=f.bond.deal ∧ s.holder=f.bond.creditor ∧
    s.since.through f.act.time=true := by
  obtain ⟨k,_,a,_,_,n,p,_,z,_⟩ := (assessed ..).mp h
  obtain ⟨_,_,_,_,d,_⟩ := (issue_iff ..).mp ((cleared_iff ..).mp z).2
  have y := ((separate_iff ..).mp d).2 _ k
  exact ⟨Ne.symm y.1,y.2,a.2.1,a.1,a.2.2.1,a.2.2.2.1⟩

def loan := {details with interestTerms:=none}
def cover : Satellite :=
  {term:={key:=77},deal:=17,primaryKey:=7,holder:=20,kind:=.guaranty,since:=⟨4,0⟩,amount:=some 70}
def trial (s : Satellite) (x := loan) :=
  usingSecurity .originalFirst (initiativePayment 40) .explanation {} x s 0
def alone (k : Key) :=
  let a := initiativePayment 100
  let b := {loan with security:=some k}
  let z := {cover with term:={key:=k}}
  checked true (Cession.Third.title a {} b) (Cession.Third.file a 15)
    a.act.time true .together [z]

theorem mismatches :
    issue .quotation (initiativePayment 40) {} {details with security:=some 7}=none ∧
    issue .explanation (initiativePayment 100) {} {details with security:=some 7}=none ∧
    issue .explanation (initiativePayment 40) {} {details with security:=some 55}=none ∧
    issue .quotation (initiativePayment 100) {} {details with interestTerms:=some 7}=none ∧
    (alone 7).isSome=false ∧ (alone 77).isSome=true ∧
    trial {cover with term:={key:=7}} {loan with security:=some 7}=[] ∧
    trial {cover with holder:=30}=[] ∧ trial {cover with primaryKey:=8}=[] ∧
    trial {cover with deal:=18}=[] ∧ trial {cover with kind:=.lateInterest}=[] ∧
    trial {cover with since:=⟨9,2⟩}=[] ∧ trial {cover with ended:=some ⟨9,1⟩}=[] ∧
    trial {cover with term:={key:=77,law:=some .retain}}=[] ∧
    trial {cover with amount:=none}=[] := by
  repeat' first | apply And.intro | rfl

theorem shares :
    ⟨⟨60,10⟩,⟨0,0⟩,⟨0,30⟩⟩ ∈ trial cover ∧
    ⟨⟨60,0⟩,⟨0,0⟩,⟨0,40⟩⟩ ∈
      usingSecurity .originalFirst (initiativePayment 40) .explanation
        {agreementKeepsSecurity:=true} loan
        {cover with term:={key:=77,contract:=some .retain}} 0 := by
  decide
end Dogma.Competition.Book

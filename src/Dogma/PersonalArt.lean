import Dogma.OfferTests


set_option autoImplicit false
namespace Dogma.Foreign.PersonalOffer.Example
open Actor
inductive Example where
  | creation (art : Key)
  | mandate (task : Key) (trust : Bool) (exceptional : Evidence)
  | concert (program genre otherGenre : Key) (cannotPlay avoidGap : Bool)
  deriving Repr, DecidableEq
def fits (o : Object) : Example → Bool
  | .creation n => o==.work n
  | .mandate n personalTrust e => o==.service n && personalTrust && e==.no
  | .concert n a b absent gap => o==.service n && a==b && absent && gap

structure Selection where
  debt : Bond
  client : Person
  chosen : Person
  performer : Person
  subject : Example
  deriving Repr, DecidableEq

def story (s : Selection) (t : Tender) :=
  s.debt==t.frame.principal && s.client==s.debt.creditor && s.chosen==s.debt.debtor &&
    s.performer==t.frame.proposal.what.giver && fits s.debt.object s.subject &&
    t.frame.assigned && !t.selectPerson.isEmpty && scope .listed t

theorem substitute (s t) (ok : story s t=true) :
    s.client=t.frame.principal.creditor ∧ s.chosen=t.frame.principal.debtor ∧
    s.performer=t.frame.proposal.what.giver ∧ s.chosen≠s.performer ∧
    exposed .listed t=[s.chosen,s.performer] ∧ must .listed t=false ∧
    Choice.accept∈options .listed t ∧ Choice.decline∈options .listed t := by
  simp only [story,Bool.and_eq_true,beq_iff_eq,assigned_iff,scope_iff,
    Bool.not_eq_true',and_assoc] at ok
  obtain ⟨d,c,a,b,_,i,z,h⟩ := ok
  rw [d] at c a
  refine ⟨c,a,b,?_⟩
  rw [a,b]
  cases e : t.selectPerson with
  | nil => simp [e,List.isEmpty] at z
  | cons x xs => exact both _ _ h i x (by simp [e])

open Tests
def author : Tender :=
  {frame:={forDebtor (.work 40) 30 5 100 with directions:=[instruction true false]},
    selectPerson:=[.contract],due:=⟨5,2⟩}
def forCase (t : Tender) (s : Example) := Selection.mk t.frame.principal 20 10 30 s
def replacement := forCase (service true) (.concert 40 2 2 true true)
def test (x : Example) := story (forCase (service true) x) (service true)

theorem manuscript :
    story (forCase author (.creation 40)) author=true ∧
    story (forCase author (.creation 41)) author=false ∧
    story {forCase author (.creation 40) with chosen:=31} author=false ∧
    atFive author [reply author .decline]=some ⟨some .decline,some true,some author.frame.principal.answer⟩ ∧
    test (.mandate 40 true .no)=true ∧ test (.mandate 40 false .no)=false ∧
    test (.mandate 40 true .unknown)=false ∧ test (.mandate 40 true .yes)=false := by
  repeat' first | apply And.intro | rfl

theorem program :
    story replacement (service true)=true ∧
    test (.concert 40 2 3 true true)=false ∧ test (.concert 40 2 2 false true)=false ∧
    test (.concert 40 2 2 true false)=false ∧
    story {replacement with performer:=31} (service true)=false ∧
    atFive (service true) []=some ⟨none,none,owing⟩ ∧
    atFive (service true) [no]=some ⟨some .decline,some true,owing⟩ ∧
    atFive (service true) [yes]=some ⟨some .accept,some true,none⟩ := by
  repeat' first | apply And.intro | rfl
end Dogma.Foreign.PersonalOffer.Example

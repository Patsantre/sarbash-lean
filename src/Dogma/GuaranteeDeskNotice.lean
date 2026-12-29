import Dogma.GuaranteeDeskWhy



set_option autoImplicit false
namespace Dogma.Guarantee.Desk
open Pause (Reason Letter)
def received (x : Case) (p : Call.Letter) :=
  Review.Parcel.date (base x) x.cut p
def lastDay (x : Case) := ((extra x).map (fun p => (received x p).day)).foldr max (receipt x).day
def dates (x : Case) := Review.window x.span x.calendar (paper x).text.reviewDays (lastDay x)
def bound (x : Case) := (dates x).map (fun w => Moment.mk w.last x.close)
theorem deadline (x b) : bound x=some b ↔ ∃ w,
    Review.window x.span x.calendar (paper x).text.reviewDays (lastDay x)=some w ∧
    ⟨w.last,x.close⟩=b := by
  simp [bound,dates,Option.map_eq_some]
theorem fromText (x b) (d : bound x=some b) :
    lastDay x + (paper x).text.reviewDays.getD 5 ≤ b.day ∧
    b.day ∉ x.calendar.closedDays ∧ b.pos=x.close ∧
    ∀ j, lastDay x+(paper x).text.reviewDays.getD 5 ≤ j → j<b.day → j ∈ x.calendar.closedDays := by
  obtain ⟨w,e,rfl⟩ := (deadline ..).mp d
  obtain ⟨a,c,t⟩ := Review.deadline _ _ _ _ _ e
  exact ⟨a,c,rfl,t⟩
structure Refusal where
  id : Key
  call : Key
  bank : Person
  recipient : Person
  time : Moment
  basis : Reason
  deriving DecidableEq, Repr
def who (x : Case) : Pause.Roles :=
  let g := doc x
  ⟨g.id,(main x).demand,g.parties.guarantor,g.parties.named,g.parties.principal⟩
def event (x : Case) (a : Refusal) :=
  entry x && a.id==(who x).doc && a.call==(who x).request &&
    a.bank==(who x).issuer && a.recipient==(who x).named &&
    (receipt x).earlier a.time && a.time.through x.cut
def supported (x : Case) (a : Refusal) :=
  event x a && decide (a.basis ∈ defects x) && resolved x &&
    (extra x).all (fun p => (received x p).earlier a.time)
def tell (x : Case) (r : Reason) (b : Moment) : Refusal :=
  ⟨(who x).doc,(who x).request,(who x).issuer,(who x).named,b,r⟩

def required (x : Case) (r : Reason) :=
  if resolved x && decide (r ∈ defects x) then (bound x).map (tell x r) else none


def notice (x : Case) (a : Refusal) :=
  if event x a && resolved x then (bound x).map (tell x a.basis) else none
theorem obligatory (x r n) : required x r=some n ↔
    resolved x=true ∧ r ∈ defects x ∧ ∃ b, bound x=some b ∧ tell x r b=n := by
  by_cases h : resolved x=true ∧ r ∈ defects x <;>
    simp [required,Option.map_eq_some,and_assoc] at *
  all_goals split <;> simp_all
theorem owed (x a n) : notice x a=some n ↔ event x a=true ∧ resolved x=true ∧
    ∃ b, bound x=some b ∧ tell x a.basis b=n := by
  cases h : event x a <;> cases e : resolved x <;> simp [notice,h,e,Option.map_eq_some]
theorem enact (x a) (h : supported x a=true) : notice x a=required x a.basis := by
  simp [supported,and_assoc] at h
  simp [notice,required,h.1,h.2.1,h.2.2.1]
structure Message where
  letter : Letter
  basis : Reason
def good (x : Case) (a : Refusal) (m : Message) :=
  (notice x a).any (fun n => Pause.notified (who x) (receipt x) n.time m.letter &&
    a.time.through m.letter.time && m.letter.time.through x.cut && m.basis==n.basis)
def performed (x : Case) (a : Refusal) (mail : List Message) :=
  mail.any (good x a)
theorem letter_iff (x a m) : good x a m=true ↔ ∃ n, notice x a=some n ∧
    m.letter.doc=(who x).doc ∧ m.letter.request=(who x).request ∧
    m.letter.sender=(who x).issuer ∧ m.letter.toParty=(who x).named ∧
    m.letter.stated=true ∧ m.letter.hold=false ∧
    (receipt x).earlier m.letter.time=true ∧ m.letter.time.through n.time=true ∧
    a.time.through m.letter.time=true ∧ m.letter.time.through x.cut=true ∧ m.basis=n.basis := by
  cases h : notice x a <;> simp [good,h,Option.any,Pause.notified,Pause.refusalNote,Pause.sent,and_assoc]
theorem evidence (x a ms) : performed x a ms=true ↔ ∃ m ∈ ms, good x a m=true := by
  simp [performed]
theorem absent (x a n) (h : notice x a=some n) :
    ∃ b, bound x=some b ∧ tell x a.basis b=n ∧ performed x a []=false := by
  obtain ⟨_,_,b,e,t⟩ := (owed ..).mp h
  exact ⟨b,e,t,rfl⟩
end Dogma.Guarantee.Desk

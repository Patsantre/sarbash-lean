import Dogma.OtherSetoffWindow
import Dogma.OtherSetoffTests
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Dogma.Offset.Delegated.Terms.Prospect
set_option maxRecDepth 22000

theorem certainSum (v b s n) :
    (∃ p ∈ future v b s, p.balance.net=n) ↔
    b.claims.notice.what.received=none ∧
      ∃ k cut r, b.claims.notice.time.earlier k=true ∧
        r ∈ report v (delivered b k) .sent s cut ∧ r.balance.net=n := by
  constructor
  · rintro ⟨p,h,m⟩
    obtain ⟨a,k,c,t,g⟩ := (prospect_iff ..).mp h
    exact ⟨a,k,c,_,t,g,m⟩
  rintro ⟨a,k,c,⟨z,t,x⟩,w,h,g⟩
  have eq : t=effect v b k := stamp _ _ _ _ _ _ _ h
  subst t
  exact ⟨⟨z,x⟩,(prospect_iff ..).mpr ⟨a,k,c,w,h⟩,g⟩

theorem allDates (v b c s y)
    (h : y ∈ b.claims.active.bars ∨ y ∈ b.claims.passive.bars) (k cut) :
    report v (delivered b k) c s cut=[] := by
  cases r : report v (delivered b k) c s cut with
  | nil => rfl
  | cons a xs =>
    have m : a ∈ report v (delivered b k) c s cut := by rw [r]; simp
    obtain ⟨_,_,_,_,_,_,u,_⟩ := (reported ..).mp m
    obtain ⟨_,_,_,_,_,_,_,_,_,clear,_⟩ := u
    have e : b.claims.active.bars=[] := clear.2.2.1
    have d : b.claims.passive.bars=[] := clear.2.2.2.1
    simp [e,d] at h

namespace Trials

def sent := Moment.mk 8 1
def arrived := Moment.mk 10 1
def base (start := Moment.mk 8 0) (expiry : Option Moment := none) :=
  let b := Tests.afterPayment 41 59
  let d := b.claims
  {b with claims:={d with
    active:={d.active with term:=.on start,expiry:=expiry}
    notice:={d.notice with what:={d.notice.what with received:=none}}}}
def early := base ⟨8,0⟩
def later := base ⟨10,0⟩
def block (x : Book) :=
  {x with claims:={x.claims with active:={x.claims.active with bars:=[.agreement]}}}
def barred := block early
def barredOther :=
  {early with claims:={early.claims with passive:={early.claims.passive with bars:=[.lifeHealth]}}}

def p : Plan := ⟨.order,⟨0,1,41,59⟩⟩
def permit (b : Book) := b.claims.delegated.any (permits {} b.claims sent .sent .part)

theorem beforeNotice :
    permit early=true ∧ permit barred=true ∧
    report {} early .sent .part sent=[] ∧ report {} barred .sent .part sent=[] ∧
    immediate {} early .sent .part=[p] ∧ immediate {} barred .sent .part=[] ∧
    future {} early .part=[p] ∧ future {} barred .part=[] ∧ future {} barredOther .part=[] ∧
    first early=⟨8,2⟩ ∧ first later=⟨10,0⟩ ∧
    report {} (delivered early arrived) .sent .part arrived=[⟨.order,arrived,p.balance⟩] ∧
    future {} (delivered early arrived) .part=[] := by
  repeat' first | apply And.intro | rfl

theorem unrestrictedTime :
    (∃ k cut r, sent.earlier k=true ∧
      r ∈ report {} (delivered early k) .sent .part cut ∧ r.balance.net=59) ∧
    (∀ v c s k cut, report v (delivered barred k) c s cut=[]) ∧
    (∀ v c s k cut, report v (delivered barredOther k) c s cut=[]) := by
  refine ⟨((certainSum {} early .part 59).mp ⟨p,?_,rfl⟩).2,?_,?_⟩
  · exact .head _
  · intro v c s; exact allDates v barred c s .agreement (.inl (.head _))
  · intro v c s; exact allDates v barredOther c s .lifeHealth (.inr (.head _))

theorem deadline :
    immediate {} later .sent .part=[] ∧
    preview {} later .sent .part ⟨9,1⟩=[] ∧
    preview {early:=.carryForward} later .sent .part ⟨9,1⟩=[p] ∧
    effect {early:=.carryForward} later ⟨9,1⟩=⟨10,0⟩ ∧
    future {} later .part=[p] ∧
    future {} (base ⟨10,0⟩ (some ⟨9,99⟩)) .part=[] ∧
    future {} (base ⟨10,0⟩ (some ⟨10,0⟩)) .part=[p] ∧
    preview {} (base ⟨10,0⟩ (some ⟨10,0⟩)) .sent .part arrived=[] ∧
    immediate {} (base ⟨8,0⟩ (some sent)) .sent .part=[p] ∧
    future {} (base ⟨8,0⟩ (some sent)) .part=[] := by
  repeat' first | apply And.intro | rfl

theorem interference :
    future {} {early with paid:=[]} .part=[] ∧
    future {} {early with paid:=early.paid++early.paid} .part=[] ∧
    future {} {early with claims:={early.claims with delegated:=none}} .part=[] ∧
    preview {} early .sent .part ⟨8,0⟩=[] := by
  repeat' first | apply And.intro | rfl

end Trials
end Dogma.Offset.Delegated.Terms.Prospect

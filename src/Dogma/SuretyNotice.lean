import Dogma.SuretyNewParty




set_option autoImplicit false
namespace Dogma.Personal.NewParty.Exact
open Assumption.Protection Life.Surety

structure Course where
  notice : Notice
  transfer : Moment
  sentAt : Nat
  receivedAt : Nat
  deriving Repr, DecidableEq

def sent (x : Course) : Moment := ⟨x.notice.dispatch,x.sentAt⟩
def served (x : Course) : Moment := ⟨x.notice.delivered,x.receivedAt⟩

structure Answer where
  body : Reply
  position : Nat
  deriving Repr, DecidableEq
def whenGiven (r : Answer) : Moment := ⟨r.body.day,r.position⟩

structure Before where
  body : Circle
  position : Nat

def earlier (a : Membership) (x : Course) (c : Before) :=
  let q := c.body
  q.explicit && q.security == x.notice.security && q.transfer == x.notice.transfer &&
    q.giver == x.notice.person && (Moment.mk q.issued c.position).earlier x.transfer &&
    (members a q).any fun xs => decide (x.notice.incoming ∈ xs)

def Prior (a : Membership) (x : Course) (c : Before) :=
  let q := c.body
  q.explicit=true ∧ q.security=x.notice.security ∧ q.transfer=x.notice.transfer ∧
    q.giver=x.notice.person ∧ (Moment.mk q.issued c.position).earlier x.transfer=true ∧
    ∃ xs, members a q=some xs ∧ x.notice.incoming ∈ xs

theorem earlier_iff (a x c) : earlier a x c=true ↔ Prior a x c := by
  cases h : members a c.body <;> simp [earlier,Prior,h,Option.any,and_assoc]

def ok (x : Course) (cut : Moment) :=
  x.transfer.through cut && x.transfer.through (sent x) && (sent x).through (served x) &&
  x.notice.person != x.notice.incoming

def Ordered (x : Course) (cut : Moment) :=
  x.transfer.through cut=true ∧ x.transfer.through (sent x)=true ∧
    (sent x).through (served x)=true ∧ x.notice.person≠x.notice.incoming

theorem ordered_iff (x cut) : ok x cut=true ↔ Ordered x cut := by
  simp [ok,Ordered,and_assoc]

def reply (v : Clock) (x : Course) (cut : Moment) (r : Answer) :=
  let n := x.notice
  let b := r.body
  b.security==n.security && b.transfer==n.transfer && b.person==n.person && b.explicit &&
    b.circle.any (fun xs => decide (n.incoming ∈ xs)) &&
    (served x).earlier (whenGiven r) && (whenGiven r).through cut && decide (b.day ≤ last v n)

def Responded (v : Clock) (x : Course) (cut : Moment) (r : Answer) :=
  let n := x.notice
  let b := r.body
  b.security=n.security ∧ b.transfer=n.transfer ∧ b.person=n.person ∧ b.explicit=true ∧
    (∃ xs, b.circle=some xs ∧ n.incoming ∈ xs) ∧ (served x).earlier (whenGiven r)=true ∧
    (whenGiven r).through cut=true ∧ b.day ≤ last v n

theorem reply_iff (v x cut r) : reply v x cut r=true ↔ Responded v x cut r := by
  cases h : r.body.circle <;> simp [reply,Responded,h,Option.any,and_assoc]

theorem differentDays (v x cut) (r : Answer) (a : Ordered x cut)
    (b : x.notice.delivered ≠ r.body.day) (c : (whenGiven r).through cut=true) :
    reply v x cut r=true ↔ Satisfies v x.notice r.body := by
  have u := a.2.2.1
  simp only [Moment.through_iff,sent,served] at u
  have d : x.notice.dispatch ≤ x.notice.delivered := by omega
  simp only [reply_iff,Responded,Satisfies,c,d,true_and]
  simp [served,whenGiven,Moment.before_iff,b]

def decision (a : Membership) (v : Clock) (x : Course) (cut : Moment)
    (qs : List Before) (rs : List Answer) : Option Status :=
  if ok x cut then
    if qs.any (earlier a x) || rs.any (reply v x cut) then some .stays
    else if last v x.notice < cut.day then some .gone else some .waiting
  else none

def Approval (a : Membership) (v : Clock) (x : Course) (cut : Moment)
    (qs : List Before) (rs : List Answer) :=
  (∃ q ∈ qs, Prior a x q) ∨ (∃ r ∈ rs, Responded v x cut r)

theorem approved (a v x cut qs rs) :
    (qs.any (earlier a x) || rs.any (reply v x cut))=true ↔ Approval a v x cut qs rs := by
  simp [Approval,List.any_eq_true,earlier_iff,reply_iff]

theorem result (a v x cut qs rs) (z : Status) :
    decision a v x cut qs rs=some z ↔ Ordered x cut ∧
      ((Approval a v x cut qs rs ∧ z=.stays) ∨ (¬Approval a v x cut qs rs ∧
        ((last v x.notice < cut.day ∧ z=.gone) ∨ (cut.day ≤ last v x.notice ∧ z=.waiting)))) := by
  simp only [decision,← ordered_iff,← approved]
  split
  · next h =>
    split
    · next g => simp [h,g]; exact eq_comm
    · next g =>
      split
      · next k => simp [h,g,k,Nat.not_le.mpr k]; exact eq_comm
      · next k => simp [h,g,k,Nat.le_of_not_lt k]; exact eq_comm
  · next h => simp [h]

theorem unknownReply (a v x cut qs rs r) (u : (whenGiven r).through cut=false) :
    decision a v x cut qs (r::rs)=decision a v x cut qs rs := by
  have g : reply v x cut r=false := by simp [reply,u]
  simp [decision,List.any,g]

end Dogma.Personal.NewParty.Exact

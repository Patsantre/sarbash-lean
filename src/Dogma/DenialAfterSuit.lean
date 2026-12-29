import Dogma.DenialAfterPayment



set_option autoImplicit false
namespace Dogma.Guarantee.BankNegative.After
open Ceiling.Delay
open Review (Dates Span)
def claim (b : Book) (t : Moment) (v : Span) := do
  let s ← review b t v
  if s.protected && decide (0<s.balance) then some (addressed b t s.balance) else none



def Action (b : Book) (t : Moment) (v : Span) (p : Ceiling.Delay.Demand) : Prop :=
  ∃ w n, Facts b t v w n ∧ 0<n ∧ (b.x.chosen.positive=false ∨ w.last<t.day) ∧
    p=addressed b t n

theorem claim_iff (b t v p) : claim b t v=some p ↔ Action b t v p := by
  constructor
  · intro h
    cases e : review b t v with
    | none => simp [claim,e] at h
    | some s =>
      simp [claim,e] at h
      exact ⟨s.period,s.balance,((review_iff ..).mp e).1,h.1.2,
        (stage e h.1.2).mp h.1.1,h.2.symm⟩
  · rintro ⟨w,n,k,pos,g,rfl⟩
    let s : State := ⟨w,n,decide (b.x.chosen.positive=false ∧ received b.x b.x.chosen.made<quota b),
      decide (w.last<t.day ∧ timelyPaid b t w<quota b)⟩
    have e : review b t v=some s := (review_iff ..).mpr ⟨k,by simp [s],by simp [s]⟩
    have act := (stage e pos).mpr g
    simp only [claim,e,Option.bind_eq_bind,Option.bind,act,Bool.true_and]
    simp [s,pos]

theorem refusal {b t v w n} (a : Facts b t v w n) (r : b.x.chosen.positive=false)
    (pos : 0<n) : claim b t v=some (addressed b t n) :=
  (claim_iff ..).mpr ⟨w,n,a,pos,.inl r,rfl⟩

theorem nonpayment {b t v w n} (a : Facts b t v w n) (d : w.last<t.day)
    (pos : 0<n) : claim b t v=some (addressed b t n) :=
  (claim_iff ..).mpr ⟨w,n,a,pos,.inr d,rfl⟩



def execution (b : Book) (t : Moment) (v : Span) (q : Judgment) := do
  let p ← claim b q.suit.submitted v
  let s ← review b t v
  if p=q.suit ∧ q.suit.submitted.earlier q.enforceable=true ∧ q.enforceable.through t=true ∧
      q.inForce=Evidence.yes ∧ 0<q.awarded ∧ q.awarded=q.suit.amount
  then some s.balance else none

def Title (b : Book) (t : Moment) (v : Span) (q : Judgment) : Prop :=
  Action b q.suit.submitted v q.suit ∧
    q.suit.submitted.earlier q.enforceable=true ∧ q.enforceable.through t=true ∧
    q.inForce=Evidence.yes ∧ 0<q.awarded ∧ q.awarded=q.suit.amount

theorem execution_iff (b t v q n) : execution b t v q=some n ↔
    Title b t v q ∧ ∃ s, Outcome b t v s ∧ s.balance=n := by
  simp only [Title,←claim_iff,←review_iff]
  cases g : claim b q.suit.submitted v <;> cases e : review b t v <;>
    simp [execution,g,e,and_assoc]

theorem recovers {b t v q n} (h : execution b t v q=some n) :
    n+spent b.x t≤b.x.face ∧ n+Court.sum (payments b.x t)=quota b ∧
    n+(received b.x t-received b.x q.suit.submitted)=q.awarded ∧
    n=min (quota b-received b.x t) q.awarded := by
  obtain ⟨⟨⟨w,k,⟨a,c,p⟩,_,_,e⟩,u,j,_,_,y⟩,s,hs,rfl⟩ := (execution_iff ..).mp h
  have eq : q.suit.amount=k := congrArg Ceiling.Delay.Demand.amount e
  have le : q.suit.submitted.through q.enforceable=true := by simp [Moment.through,u]
  have m : received b.x q.suit.submitted≤received b.x t :=
    Court.later _ _ _ _ (Court.keep _ _ _ le j)
  have l := (allocation a c p).1
  have now := (allocation hs.1.1 hs.1.2.1 hs.1.2.2).1
  have u' := funded ((review_iff ..).mpr hs)
  exact ⟨u'.2.1,u'.1,by omega,by omega⟩


theorem combined {x p t v q r n m}
    (h : execution ⟨x,some p⟩ t v q=some n)
    (k : execution (reverse x p) t v r=some m) :
    spent x t+n+m≤x.face ∧ n+received x t≤x.request.requested ∧
    m+received (sibling x p) t≤p.request.requested := by
  obtain ⟨_,s,hs,rfl⟩ := (execution_iff ..).mp h
  obtain ⟨_,z,hz,rfl⟩ := (execution_iff ..).mp k
  have split : spent x t=received x t+received (sibling x p) t :=
    (splitRegister hs.1.2.2).1
  have a := (allocation hs.1.1 hs.1.2.1 hs.1.2.2).1
  have b := (allocation hz.1.1 hz.1.2.1 hz.1.2.2).1
  change s.balance+received x t=min x.request.requested (x.face-p.request.requested) at a
  change z.balance+received (sibling x p) t=min p.request.requested (x.face-x.request.requested) at b
  have lim := (splitRegister hs.1.2.2).2.2.2
  change spent x t≤x.face at lim
  omega



theorem proper {b t v s} (h : review b t v=some s) (yes : b.x.chosen.positive=true)
    (paid : timelyPaid b t s.period=b.x.request.requested) (d : Terms) :
    s.balance=0 ∧ s.protected=false ∧ claim b t v=none ∧ extra b t s d=some zero ∧
      spent b.x t≤b.x.face := by
  obtain ⟨⟨a,c,p⟩,r,j⟩ := (review_iff ..).mp h
  obtain ⟨e,l,m⟩ := allocation a c p
  have early := throughTerm b t s.period
  have n : s.balance=0 := by omega
  have i : s.wrongful=false := by simpa [yes] using r
  have k : s.delayed=false := by
    simpa [show ¬timelyPaid b t s.period<quota b by omega] using j
  exact ⟨n,by simp [State.protected,i,k],by simp [claim,h,n],by simp [extra,k],by omega⟩


theorem previous (b : Book) (t v) (a : b.x.chosen.positive=true) :
    review b t v=BankNegative.review b t v := by
  simp [review,BankNegative.review,check,BankNegative.check,consistentAt,a]

theorem notWrongful (b t v s) (h : review b t v=some s)
    (full : quota b≤received b.x b.x.chosen.made) : s.wrongful=false := by
  have r := ((review_iff ..).mp h).2.1
  exact Bool.eq_false_iff.mpr (fun u => (Nat.not_lt_of_le full) (r.mp u).2)

end Dogma.Guarantee.BankNegative.After

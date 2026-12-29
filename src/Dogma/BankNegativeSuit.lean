import Dogma.BankNegative




set_option autoImplicit false
namespace Dogma.Guarantee.BankNegative
open Ceiling.Delay
open Review (Dates Span)
open Review.Parcel (timePaid linked before)
open Ledger (total)

structure State where
  period : Dates
  balance : Nat
  wrongful : Bool
  delayed : Bool
  deriving DecidableEq, Repr

def timelyPaid (b : Book) (t : Moment) (w : Dates) :=
  timePaid (Ceiling.Delay.record b.x) t w b.x.paid

def review (b : Book) (t : Moment) (v : Span) : Option State := do
  let w ← check b.x t v
  if compatible b t v then
    let z ← register b t
    return ⟨w,z.onDemand,!b.x.chosen.positive && decide (0<quota b),
      decide (w.last<t.day ∧ timelyPaid b t w<quota b)⟩
  else none

def Facts (b : Book) (t : Moment) (v : Span) (w : Dates) (n : Nat) : Prop :=
  Checked b.x t v w ∧ Compatible b t v ∧ Posted b t n

def Outcome (b : Book) (t : Moment) (v : Span) (s : State) : Prop :=
  Facts b t v s.period s.balance ∧
  (s.wrongful=true ↔ b.x.chosen.positive=false ∧ 0<quota b) ∧
  (s.delayed=true ↔ s.period.last<t.day ∧ timelyPaid b t s.period<quota b)

theorem review_iff (b t v s) : review b t v=some s ↔ Outcome b t v s := by
  cases s with
  | mk w n r d =>
    have bool (y : Bool) (P : Prop) [Decidable P] :
        (y=true ↔ P) ↔ decide P=y := by cases y <;> simp
    have neg (y : Bool) : decide (y=false) = !y := by cases y <;> rfl
    simp only [Outcome,Facts,←check_iff,←compatible_iff,←posted_iff,bool]
    cases a : check b.x t v <;> cases c : compatible b t v <;> cases g : register b t <;>
      simp [review,a,c,g,and_assoc,neg] <;> intros <;> subst_vars <;> simp [eq_comm,neg]

theorem throughTerm (b t w) : timelyPaid b t w≤received b.x t := by
  let p := linked (Ceiling.Delay.record b.x) t
  suffices ∀ es, total (fun e => p e && decide (e.time.day≤w.last)) es≤total p es from
    this (before t b.x.paid)
  intro es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    cases a : p e <;> cases j : decide (e.time.day≤w.last) <;>
      simp [total,a,j] <;> omega

theorem funded {b t v s} (h : review b t v=some s) :
    s.balance+Court.sum (payments b.x t)=quota b ∧
    s.balance+spent b.x t≤b.x.face ∧
    s.balance+received b.x t≤b.x.request.requested := by
  obtain ⟨⟨a,c,p⟩,_⟩ := (review_iff ..).mp h
  rw [Court.oneSum]
  exact allocation a c p

def State.protected (s : State) := s.wrongful || s.delayed



theorem stage {b t v s} (h : review b t v=some s) (pos : 0<s.balance) :
    s.protected=true ↔ b.x.chosen.positive=false ∨ s.period.last<t.day := by
  obtain ⟨⟨a,c,p⟩,r,d⟩ := (review_iff ..).mp h
  have m := (allocation a c p).1
  have l := throughTerm b t s.period
  rw [State.protected,Bool.or_eq_true,r,d]
  simp [show 0<quota b by omega,show timelyPaid b t s.period<quota b by omega]

def addressed (b : Book) (t : Moment) (n : Nat) : Ceiling.Delay.Demand :=
  let g := b.x.d.text
  ⟨t,g.id,b.x.request.main.demand,g.parties.named,g.parties.guarantor,g.object,n⟩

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
    let s : State := ⟨w,n,decide (b.x.chosen.positive=false ∧ 0<quota b),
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

def reverse (x : Ceiling.Delay.Case) (p : Entry) : Book :=
  ⟨sibling x p, some ⟨x.request,x.stamps,x.chosen⟩⟩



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




theorem approved {b t v s} (h : review b t v=some s) (ok : b.x.chosen.positive=true)
    (room : quota b=b.x.request.requested) (p : Ceiling.Delay.Demand) :
    claim b t v=some p ↔ protect b.x v t=some p := by
  obtain ⟨⟨a,c,u⟩,r,d⟩ := (review_iff ..).mp h
  have net := (allocation a c u).1
  have eq : s.balance=b.x.request.requested-received b.x t := by omega
  have nog : s.wrongful=false := by simpa [ok] using r
  have seen : packet b.x t=true := by
    simp only [Checked] at a
    simp [packet,a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2.1,
      a.2.2.2.2.2.2.1,a.2.2.2.2.2.2.2.1]
  obtain ⟨_,_,_,_,_,_,_,_,j,k,i⟩ := a
  rw [protected_iff]
  simp only [claimed,approval,ok,seen,Bool.and_self,i,j,k,Review.Parcel.delay,
    true_and,Option.some.injEq,exists_eq_left,exists_eq_left',exists_eq_right]
  have pos : 0<s.balance ↔ received b.x t<b.x.request.requested := by omega
  rw [room] at d
  simp [claim,h,State.protected,nog,d,pos]
  rw [eq]
  constructor
  · rintro ⟨⟨⟨l,f⟩,m⟩,e⟩
    exact ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl,f,l⟩,m,e⟩
  · rintro ⟨_,_,_,_,⟨rfl,rfl,rfl,rfl,f,l⟩,m,e⟩
    exact ⟨⟨⟨l,f⟩,m⟩,e⟩

end Dogma.Guarantee.BankNegative

import Dogma.ReplyTitle



set_option autoImplicit false
namespace Dogma.Secondary.Correspondence.Settlement.Writ
open Triangle Notice.Attendance
inductive Mode where | ordinary | suit deriving Repr, DecidableEq

def sameDocument (x : Claim) : Notice.Suit :=
  ⟨x.demand.uid,x.demand.deal,x.demand.time,x.demand⟩
def link (v : Mode) (x : Claim) (a : Notice.File) :=
  match v with
  | .ordinary => true
  | .suit => a.suit.all (fun s => s==sameDocument x)
def separate (v : Mode) (a : Notice.File) :=
  match v with
  | .ordinary => a
  | .suit => {a with suit:=none}
def dossier (v : Mode) (x : Claim) (a : Notice.File) :=
  match v with
  | .ordinary => Notice.relation x a
  | .suit => process x (some (x.demand.uid,x.demand.time))

def Seen (v : Mode) (x : Claim) (a : Notice.File) :=
  (v=.suit → ∀ s,a.suit=some s → s=sameDocument x) ∧
  Notice.Attributed x (separate v a) ∧ Incoming x.file.relation x.demand ∧ a.complete=.yes

def checked (v : Mode) (x : Claim) (a : Notice.File) :=
  link v x a && Notice.fits x (separate v a) && submitted x.file.relation x.demand &&
    a.complete==.yes

theorem recognized (v x a) : checked v x a=true ↔ Seen v x a := by
  cases v <;> cases h : a.suit <;>
    simp [checked,Seen,link,Option.all,h,incoming,Notice.linked,and_assoc]

def progress (v : Mode) (x : Claim) (a : Notice.File) (t : Moment) :=
  let b := Notice.seen a t
  let p := dossier v x b
  if x.demand.time.through t && checked v x b then
    some (Notice.At.mk (Warning.informed p ⟨t.day,t.pos+1⟩ b.letters) p.suit.isSome
      (Warning.joined p ⟨t.day,t.pos+1⟩ b.joins))
  else none

theorem facts (v x a t z) : progress v x a t=some z ↔
    let b := Notice.seen a t
    let p := dossier v x b
    x.demand.time.through t=true ∧ Seen v x b ∧ z=⟨Warning.informed p ⟨t.day,t.pos+1⟩ b.letters,
      p.suit.isSome,Warning.joined p ⟨t.day,t.pos+1⟩ b.joins⟩ := by
  simp [progress,recognized,and_assoc]
  intros;exact eq_comm

theorem ordinary (x a t) : progress .ordinary x a t=atCut x a t := by
  simp [progress,atCut,checked,link,separate,dossier,and_assoc,and_left_comm,and_comm]

def noReuse (v : Mode) (p : Payment) (es : List Answer) (b : Notice.File) :=
  let u := separate v b
  Notice.apart p u &&
    (events p es).all (fun e => decide (e.uid∉Notice.added u ∧ e.time∉Notice.moments u) &&
      e.what.received.all (fun r => decide (r∉Notice.moments u)))

def attend (v : Mode) (h : Warning.Horizon) (p : Payment) (es : List Answer) (a : Notice.File) :=
  let b := Notice.seen a p.cut
  if posted p es && checked v p.x b && noReuse v p es b then
    Warning.observed h (dossier v p.x b) p.actual.time p.cut b.letters b.joins
  else none

theorem observed (v h p es a r) : attend v h p es a=some r ↔
    let b := Notice.seen a p.cut
    posted p es=true ∧ Seen v p.x b ∧ noReuse v p es b=true ∧
    Warning.observed h (dossier v p.x b) p.actual.time p.cut b.letters b.joins=some r := by
  have test (q : Bool) (o : Option Bool) :
      (if q then o else none)=some r ↔ q=true ∧ o=some r := by cases q <;> simp
  simp only [attend,test,Bool.and_eq_true,recognized,and_assoc]

theorem atPayment (v p es a) :
    attend v .paid p es a=some true ↔
    let b := Notice.seen a p.cut
    let u := dossier v p.x b
    posted p es=true ∧ Seen v p.x b ∧ noReuse v p es b=true ∧
    p.actual.time.through p.cut=true ∧
    (∀ i t,u.suit=some (i,t) → u.called.through t=true ∧ t≠p.actual.time) ∧
    (∃ e∈b.letters, Warning.Proper u e u.callId u.called p.actual.time) ∧
    (∀ i t,u.suit=some (i,t) → t.earlier p.actual.time=true →
      ∃ e∈b.joins, Warning.Proper u e i t p.actual.time) := by
  simp only [observed,Warning.prior,Warning.duties_iff]

theorem concurrent (p es a) (ok : attend .suit .paid p es a=some true) :
    let b := Notice.seen a p.cut
    let u := dossier .suit p.x b
    (∃ e∈b.letters, Warning.Proper u e p.x.demand.uid p.x.demand.time p.actual.time) ∧
    (∃ e∈b.joins, Warning.Proper u e p.x.demand.uid p.x.demand.time p.actual.time) := by
  obtain ⟨k,_,_,_,_,m,n⟩ := (atPayment ..).mp ok
  exact ⟨m,n _ _ rfl (parties _ _ k).1⟩

theorem later (v p es a) :
    attend v .review p es a=some true ↔
    let b := Notice.seen a p.cut
    let u := dossier v p.x b
    posted p es=true ∧ Seen v p.x b ∧ noReuse v p es b=true ∧
    p.actual.time.through p.cut=true ∧ (∀ i t,u.suit=some (i,t) → u.called.through t=true) ∧
    (∃ e∈b.letters,Warning.Proper u e u.callId u.called p.actual.time) ∧
    ∀ i t,u.suit=some (i,t) → t.through p.cut=true →
      ∃ e∈b.joins,Warning.Proper u e i t ⟨p.cut.day,p.cut.pos+1⟩ := by
  simp only [observed,Warning.later]
end Dogma.Secondary.Correspondence.Settlement.Writ

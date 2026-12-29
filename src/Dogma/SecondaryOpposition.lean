import Dogma.SecondaryAttendance



set_option autoImplicit false
namespace Dogma.Secondary.Triangle.Opposition
open Notice.Attendance

structure Objection where
  id : Key
  holder : Person
  opponent : Person
  deal : Deal
  debt : Key
  previous : Key
  heldThen : Dogma.Evidence
  deriving Repr, DecidableEq

structure Request where
  bill : Item Title
  first : Dogma.Evidence
  deriving Repr, DecidableEq

def permitted (p : Payment) (a : Notice.File) (limit : Nat) (q : Request) :=
  let t := q.bill
  let n := t.what.amount
  q.first==.yes && t.deal==p.x.file.relation.debt.deal && t.what==title p n &&
    decide (0<n ∧ n≤limit) && p.cut.earlier t.time &&
    Notice.fits p.x (Notice.seen a t.time) && Notice.apart p (Notice.seen a t.time) &&
    decide (t.time∉Notice.moments (Notice.seen a t.time)) &&
    decide (t.uid∉oldIds p.x ++ newIds p ++ Notice.added (Notice.seen a t.time)) &&
    (p.x.file.papers t.uid).isNone

def InBounds (p : Payment) (a : Notice.File) (limit : Nat) (q : Request) :=
  let t := q.bill
  let n := t.what.amount
  q.first=.yes ∧ t.deal=p.x.file.relation.debt.deal ∧ t.what=title p n ∧
    0<n ∧ n≤limit ∧ p.cut.earlier t.time=true ∧
    Notice.Attributed p.x (Notice.seen a t.time) ∧ Notice.apart p (Notice.seen a t.time)=true ∧
    t.time∉Notice.moments (Notice.seen a t.time) ∧
    t.uid∉oldIds p.x ++ newIds p ++ Notice.added (Notice.seen a t.time) ∧
    p.x.file.papers t.uid=none

theorem within (p a f q) : permitted p a f q=true ↔ InBounds p a f q := by
  have h (s : Option (Item Offset.Statement)) : s.isNone=true ↔ s=none := by cases s <;> simp
  simp [permitted,InBounds,h,Notice.linked,and_assoc]

def fitsBill (p : Payment) (a : Notice.File) (f : Flow) := permitted p a f.used
def Addressed (p : Payment) (a : Notice.File) (f : Flow) := InBounds p a f.used
theorem bill (p a f q) : fitsBill p a f q=true ↔ Addressed p a f q := within ..

def belongs (p : Payment) (m : Objection) :=
  let b := p.x.file.relation.debt
  m.holder==b.debtor && m.opponent==b.creditor && m.deal==b.deal &&
    m.debt==b.key && m.previous==p.x.demand.uid

def Earlier (p : Payment) (m : Objection) :=
  let b := p.x.file.relation.debt
  m.holder=b.debtor ∧ m.opponent=b.creditor ∧ m.deal=b.deal ∧
    m.debt=b.key ∧ m.previous=p.x.demand.uid

theorem related (p m) : belongs p m=true ↔ Earlier p m := by simp [belongs,Earlier,and_assoc]


def power (performed : Bool) (e : Dogma.Evidence) : Dogma.Evidence :=
  if performed then .no else e

def respond (v : Warning.Horizon) (p : Payment) (a : Notice.File) (f : Nat)
    (q : Request) (m : Objection) : Option Dogma.Evidence :=
  if Warning.defaultRoute p.x.file.relation.basis==.recourse &&
     permitted p a f q && belongs p m then (acts v p a).map (fun b => power b m.heldThen)
  else none

theorem withinRule (v p a f q m z) : respond v p a f q m=some z ↔
    Warning.defaultRoute p.x.file.relation.basis=.recourse ∧
    InBounds p a f q ∧ Earlier p m ∧
    ∃ b,acts v p a=some b ∧ power b m.heldThen=z := by
  cases h : acts v p a <;> simp [respond,h,within,related,and_assoc]

def rule (v : Warning.Horizon) (p : Payment) (a : Notice.File) (f : Flow) :=
  respond v p a f.used

theorem lawful (v p a f q m z) : rule v p a f q m=some z ↔
    Warning.defaultRoute p.x.file.relation.basis=.recourse ∧
    Addressed p a f q ∧ Earlier p m ∧
    ∃ b,acts v p a=some b ∧ power b m.heldThen=z := withinRule ..

def ask (v : Warning.Horizon) (p : Payment) (a : Notice.File) (q : Request) (m : Objection) :=
  (ledger p p.x.file.relation.debt.units).bind (fun f => rule v p a f q m)

theorem transfer (v p a q m) : ask v p a q m=some .yes ↔
    (∃ f,ledger p p.x.file.relation.debt.units=some f ∧ Addressed p a f q) ∧
    Warning.defaultRoute p.x.file.relation.basis=.recourse ∧
    Earlier p m ∧ m.heldThen=.yes ∧ acts v p a=some false := by
  cases h : ledger p p.x.file.relation.debt.units with
  | none => simp [ask,h,Option.bind]
  | some f =>
    simp only [ask,h,Option.bind,lawful]
    cases g : acts v p a <;> simp [g]
    next b =>
      cases b <;> simp [power]
      exact ⟨fun ⟨u,t,k,m⟩ => ⟨t,u,k,m⟩,fun ⟨t,u,k,m⟩ => ⟨u,t,k,m⟩⟩

theorem holder {v p a q m} (h : ask v p a q m=some .yes) :
    ∃ t,consequence p=some (.recourse t) ∧ q.bill.what.amount≤t.amount ∧
      m.holder=t.debtor ∧ m.opponent=p.x.demand.what.sender ∧
      q.bill.what.creditor=t.creditor ∧ q.bill.what.debtor=m.holder ∧
      t.start.earlier q.bill.time=true ∧ q.bill.what.paid=t.paid := by
  obtain ⟨⟨f,k,_,_,j,s,l,d,_⟩,r,⟨u,b,_⟩,_⟩ := (transfer ..).mp h
  have t := (acquired p (title p f.used)).mpr ⟨r,f,k,Nat.lt_of_lt_of_le s l,rfl⟩
  obtain ⟨_,e,_,_,_,_,_,_,_,_,_⟩ := onlyAfter t
  obtain ⟨_,_,x,y,_⟩ := (closed ..).mp k
  have g := (identity ((hearing ..).mpr y)).1
  refine ⟨_,t,l,u,b.trans g.symm,?_,?_,?_,?_⟩
  · rw [j];rfl
  · rw [j];exact u.symm
  · simp only [Moment.before_iff,Moment.through_iff] at e d ⊢
    omega
  · rw [j];rfl

theorem fault {p a q m} (h : ask .paid p a q m=some .yes) :
    let u := Notice.seen a p.cut
    let r := Notice.relation p.x u
    (¬∃ e∈u.letters, Warning.Proper r e r.callId r.called p.actual.time) ∨
    (∃ i t,r.suit=some (i,t) ∧ t.earlier p.actual.time=true ∧
       ¬∃ e∈u.joins, Warning.Proper r e i t p.actual.time) := by
  have w := (transfer ..).mp h |>.2.2.2.2
  obtain ⟨_,_,_,_,_,y⟩ := (afterPay ..).mp w
  have u := ((Warning.prior ..).mp y).2.2
  exact (Warning.missed ..).mp (by simp [Warning.omission,u])

end Dogma.Secondary.Triangle.Opposition

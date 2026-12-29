import Dogma.EstimateBefore



set_option autoImplicit false
namespace Dogma.Guarantee.EstimateBoth.Preliminary

structure Inquiry where
  outline : Outline
  history : History
  date : Moment
  sheets : Sheets
  named : Option (Person × Moment)

def known (t : Moment) (n : Option (Person × Moment)) : Option Person :=
  n.bind fun a => if a.2.through t then some a.1 else none

def usable (p : Outline) (t : Moment) (s : Sheets) (n : Option Person) : Bool :=
  p.debt.object==.money p.currency && p.debt.debtor != p.debt.creditor &&
    p.bank != p.debt.debtor && p.bank != p.debt.creditor &&
    decide (0<p.cap) && decide (p.cap≤p.debt.units) &&
    fits p t p.debt.debtor s.principal && fits p t p.debt.creditor s.incumbent &&
    match n with
    | none => true
    | some b => b != p.bank && b != p.debt.debtor && b != p.debt.creditor &&
      s.candidate.any (fits p t b)

def Usable (p : Outline) (t : Moment) (s : Sheets) (n : Option Person) :=
  p.debt.object=.money p.currency ∧ p.debt.debtor≠p.debt.creditor ∧
    p.bank≠p.debt.debtor ∧ p.bank≠p.debt.creditor ∧
    0<p.cap ∧ p.cap≤p.debt.units ∧
    Fits p t p.debt.debtor s.principal ∧ Fits p t p.debt.creditor s.incumbent ∧
    ∀ b, n=some b → b≠p.bank ∧ b≠p.debt.debtor ∧ b≠p.debt.creditor ∧
      ∃ a, s.candidate=some a ∧ Fits p t b a

theorem usable_iff (p t s n) : usable p t s n=true ↔ Usable p t s n := by
  cases n <;> cases e : s.candidate <;>
    simp [usable,Usable,e,Option.any,fits_iff,and_assoc]

structure PartyRisk where
  person : Person
  available : Nat
  ifPaidTwice : Risk
  deriving Repr, DecidableEq

def bothPaid (p : Outline) (h : History) (t : Moment) (free : Nat) (a : Statement) :
    PartyRisk :=
  ⟨a.owner,a.free,⟨warning p h t a.owner,p.cap-a.free,
    Match.exposure (free+min p.cap a.free) p.debt.units p.cap⟩⟩

theorem threshold (p h t free a) (pos : 0 < (Outline.cap p)) :
    (bothPaid p h t free a).ifPaidTwice.bankAfterRefund=0 ↔
    p.debt.units+p.cap≤free+min p.cap a.free := by
  simp only [bothPaid,Match.exposure]
  omega

structure Snapshot where
  activity : Key
  lateHere : Bool
  lateElsewhere : Bool
  capital : Nat
  mainGap : Nat
  feeGap : Nat
  current : PartyRisk
  proposed : Option PartyRisk
  deriving Repr, DecidableEq

def observe (p : Outline) (h : History) (t : Moment) (s : Sheets) (n : Option Person) :
    Snapshot :=
  let f := s.principal.free
  let stress := bothPaid p h t f
  ⟨s.activity,h.bills.any (late p t true),h.bills.any (late p t false),f,
    p.debt.units-f,p.fee-f,stress s.incumbent,n.bind fun _ => s.candidate.map stress⟩

def analyze (q : Inquiry) : Option Snapshot :=
  let h := visible q.history q.date
  let n := known q.date q.named
  if usable q.outline q.date q.sheets n && valid q.outline q.date h
    then some (observe q.outline h q.date q.sheets n) else none

theorem analyze_iff (q x) : analyze q=some x ↔
    Usable q.outline q.date q.sheets (known q.date q.named) ∧
    Coherent q.outline q.date (visible q.history q.date) ∧
    observe q.outline (visible q.history q.date) q.date q.sheets (known q.date q.named)=x := by
  simp [analyze,usable_iff,valid_iff,and_assoc]

theorem hidden (q : Inquiry) (a : LaterDemand) (u : a.prior.seen.through q.date=false) :
    analyze {q with history:={q.history with demands:=a::q.history.demands}}=analyze q := by
  simp [analyze,visible,u]

theorem hiddenBill (q : Inquiry) (a : DatedBill) (u : a.prior.seen.through q.date=false) :
    analyze {q with history:={q.history with bills:=a::q.history.bills}}=analyze q := by
  simp [analyze,visible,u]

theorem notYet (q : Inquiry) (b t) (u : Moment.through t q.date=false) :
    analyze {q with named:=some (b,t)}=analyze {q with named:=none} := by
  simp [analyze,known,u]

theorem unavailable (q x) (k : known (Inquiry.date q) q.named=none)
    (v : analyze q=some x) : x.proposed=none := by
  rw [← ((analyze_iff ..).mp v).2.2,k]
  rfl

theorem missing (q : Inquiry) (b) (k : known q.date q.named=some b)
    (v : q.sheets.candidate=none) : analyze q=none := by
  simp [analyze,k,usable,v,Option.any]

end Dogma.Guarantee.EstimateBoth.Preliminary

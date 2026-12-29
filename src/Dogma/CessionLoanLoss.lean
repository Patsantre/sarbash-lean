import Dogma.CessionLoan
set_option autoImplicit false
namespace Dogma.Cession.Exchange.Bank

structure Need where
  account : Credit
  defect : Key
  available : Moment
  forced : Evidence
  anyway : Nat
  included : Nat
  deriving Repr, DecidableEq

def cost (x : File) (u : Review) (c : Credit) (n : Need) : Expense :=
  ⟨x.contract,c.currency,
    ⟨c.receipt.uid,x.m.key,.foundational u.ground,c.receipt.time.day,c.known.day,
      c.receipt.what.units,n.anyway,n.included,x.m⟩⟩

def shows (u : Review) (c : Credit) (n : Need) (seen : Moment) :=
  n.account==c && u.ground==n.defect && n.forced==.yes &&
    u.known.through n.available && c.known.through n.available && n.available.through seen &&
    decide (n.anyway≤c.receipt.what.units)

def recover (x : File) (u : Review) (c : Credit) (n : Need)
    (t seen : Moment) (ps : Entries) (v : Return.Test) := do
  let _ ← money x c t seen ps
  guard (shows u c n seen && answer x u seen==Evidence.yes)
  let report ← auditCosts x u v t seen ps [cost x u c n]
  return report.title

theorem result (x u c n t seen ps v z) :
    recover x u c n t seen ps v=some z ↔
      (∃ p, money x c t seen ps=some p) ∧
      n.account=c ∧ u.ground=n.defect ∧ n.forced=.yes ∧ u.known.through n.available=true ∧
      c.known.through n.available=true ∧ n.available.through seen=true ∧
      n.anyway≤c.receipt.what.units ∧ answer x u seen=.yes ∧
      ∃ l, auditCosts x u v t seen ps [cost x u c n]=some l ∧ l.title=z := by
  cases h : money x c t seen ps with
  | none => simp [recover,h]
  | some p =>
    cases k : auditCosts x u v t seen ps [cost x u c n] <;> simp [recover,h,k,guard,shows,and_assoc]

theorem amount {x u c n t seen ps v r d}
    (h : recover x u c n t seen ps v=some (.invalid (.due r d))) :
    r=paid x t ps ∧ n.included≤r ∧ d+n.included+n.anyway=c.receipt.what.units ∧
    c.receipt.what.giver=x.m.next ∧ c.receipt.what.recipient=c.loan.issue.what.giver ∧
    c.loan.issue.what.recipient=x.m.next := by
  obtain ⟨⟨p,f⟩,_,_,_,_,_,_,k,g,l,q,s⟩ := (result ..).mp h
  obtain ⟨_,party⟩ := notPrincipal f
  obtain ⟨rfl,cap,add⟩ := countedOnce q s
  have a := ((failure_iff ..).mp g)
  obtain ⟨_,_,j,o,_⟩ := a
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pay,_,known,_⟩ := (money_iff ..).mp f
  have read := ((auditCosts_iff ..).mp q).2.2.2
  have form := ((report_iff ..).mp read).1
  have date : x.m.date.through t=true := ((formed_iff ..).mp (Bool.and_eq_true .. ▸ form).1).1
  have days : x.m.date.day≤t.day ∧ x.m.date.day≤u.known.day ∧ u.known.day≤seen.day ∧
      c.receipt.time.day≤t.day ∧ c.known.day≤seen.day := by
    simp only [Moment.through_iff] at j o pay known date
    omega
  obtain ⟨da,db,dc,dd,de⟩ := days
  simp [assessed,cost,found,Return.basis,Warranty.defects,Warranty.reaches,Warranty.inTime,
        Warranty.matched,Warranty.shift,Return.eligible,Return.sum,da,db,dc,dd,de] at add cap
  exact ⟨rfl,cap,by omega,party⟩
end Dogma.Cession.Exchange.Bank

import Dogma.JoinedPayAnswers
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 8500000
namespace Dogma.Joined.Payments
open Cession Offset
open Windup.Security

theorem samePlan (b p y) (a : (p,y) ∈ (run b).answers) :
    y=result b p ∧ Regular b ∧ b.original.other.noBar.allows p.noBar=true := by
  have h := (run_iff b p y).mp a
  exact ⟨((result_iff _ h.1 p y).mpr h.2.2).symm,h.1,h.2.1⟩

theorem uniquePlan (b p y z) (a : (p,y) ∈ (run b).answers)
    (a' : (p,z) ∈ (run b).answers) : y=z :=
  (samePlan b p y a).1.trans (samePlan b p z a').1.symm

theorem books (b p y) (a : (p,y) ∈ (run b).answers) :
    let f := b.original
    y.firstPart.entries.map Receipt.actual=early b ∧
    y.secondPart.entries.map Receipt.actual=late b ∧
    taken y.firstPart.entries + idle y.firstPart.entries +
    (taken y.secondPart.entries + idle y.secondPart.entries)=sent (f.cash::b.more) ∧
    taken y.firstPart.entries + y.setoff.used + taken y.secondPart.entries +
      y.written=f.principal.amount ∧
    y.setoff.used+y.ended=f.other.amount ∧
    y.setoff.used≤y.setoff.available ∧
    (0<y.setoff.used → f.letter.what.received=some f.testAt) ∧
    y.secondPart.balance.Safe ∧ y.preserved≤y.written ∧
    y.preserved≤f.court.amount := by
  obtain ⟨rfl,h,_⟩ := samePlan b p y a
  let f := b.original
  let l := applyAll f (first f) (early b)
  let u := settle f p l.balance
  let r := applyAll f u.rest (late b)
  obtain ⟨l1,l2,l3,_,ls⟩ := total f _ (initial b h) (early b)
  obtain ⟨u1,_,_,u4,u5,us⟩ := safe f h.1 p l.balance ls
  obtain ⟨r1,r2,r3,_,rs⟩ := total f u.rest us (late b)
  refine ⟨l1,r1,(congr (congrArg Nat.add l2) r2).trans (visit b h),?_,u4,u1,
    (capacity f h.1 p l.balance.openDebt).2.2.2,rs,
    Nat.le_trans (bound f p r.balance).1 rs,(bound f p r.balance).2⟩
  change taken l.entries+u.used+taken r.entries+r.balance.openDebt=(first f).openDebt
  change taken r.entries+r.balance.openDebt=u.rest.openDebt at r3
  change u.used+u.rest.openDebt=l.balance.openDebt at u5
  rw [Nat.add_assoc, r3, Nat.add_assoc, u5]
  exact l3

theorem everyReceipt (b p y) (a : (p,y) ∈ (run b).answers) (e : Receipt)
    (m : e ∈ y.firstPart.entries ∨ e ∈ y.secondPart.entries) :
    let f := b.original
    (e.addressed=true ↔ Directed f e.actual) ∧ e.used+e.unapplied=e.actual.what.units ∧
    (0<e.used → Directed f e.actual) ∧ e.after.Safe ∧
    ∃ c : Balance, c.Safe ∧ Proper f c e.actual e := by
  obtain ⟨rfl,h,_⟩ := samePlan b p y a
  let f := b.original
  have ls := (total f _ (initial b h) (early b)).2.2.2.2
  have us := (safe f h.1 p _ ls).2.2.2.2.2
  rcases m with m|m
  · exact individual _ h.1 _ (initial b h) (early b) e m
  · exact individual _ h.1 _ us (late b) e m

theorem closed (b p y) (a : (p,y) ∈ (run b).answers) :
    let f := b.original
    let t := y.secondPart.balance
    Mail.transfer (Mail.beginAt f.initial) f.move f.conveyance.cause true = some f.balance ∧
    Windup.writeOff (debtBook f t) .debtor f.closing.when f.observed f.noSuccessor=some y.written ∧
    Windup.writeOff (assetBook f p y.ended) .creditor f.closing.when f.observed f.other.retained=
      some y.ended ∧
    Windup.Security.link (protection f t)=true ∧
    (∀ j, protectedUnit {} (protection f t) [f.answerTo] f.closing.when f.observed j=true ↔
      j<y.preserved) ∧
    covered {} (protection f t) [f.answerTo] f.closing.when f.observed=y.preserved ∧
    covered {} (protection f t) [f.answerTo,f.answerTo] f.closing.when f.observed=y.preserved := by
  have rs := (books _ _ _ a).2.2.2.2.2.2.2.1
  obtain ⟨rfl,h,_⟩ := samePlan b p y a
  let f := b.original
  let t := (result b p).secondPart.balance
  have q := liquidate f h.1 t
  exact ⟨(f.successors h.1).2,q.1,otherSide f h.1 p _,q.2,byUnit f h.1 p t rs,
    sameSaved f h.1 p t rs⟩

end Dogma.Joined.Payments

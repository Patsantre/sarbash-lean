import Dogma.CessionWholeTests
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Dogma.Cession.Bank.Whole.Transit

theorem orderBoundary (x i p t a v b z)
    (ok : review x i p t a v b = some z) : x.m.date.earlier i.ordered = true := by
  obtain ⟨_,_,_,h,_⟩ := (review_iff ..).mp ok
  simp only [wholePosting,Bool.and_eq_true,and_assoc] at h
  exact h.2.2.2.1




def linked (x : Placement) (i : Instruction) (p : Posting) (t : Moment) (e : Evidence) :=
  e == .yes && i.reference==x.m && i.payer==x.m.debtor && i.id != x.m.id &&
  i.number==x.former && p.number==x.former &&
  i.ordered.through p.booked && x.m.date.earlier p.booked && p.booked.through t &&
  decide (0<i.amount ∧ i.amount≤x.r.b.units) &&
  p.id != i.id && p.id != x.m.id && p.order==i.id && p.reference==x.m &&
  p.fromParty==x.m.debtor && p.unit==x.unit && p.amount==i.amount && p.received

def statement (x : Placement) (i : Instruction) (p : Posting) (t : Moment)
    (e : Evidence) (ls : List Mail.Letter) : Option (Reach × Option Range) := do
  let s ← place x t
  guard (linked x i p t e)
  let r := mode x p ⟨.writing,ls,[]⟩
  return (r,(rooms r s.prior.b.units s.acquired.b.units).map (fun k => range k p.amount))

theorem before (x i p t e ls r z) (h : statement x i p t e ls = some (r,z)) :
    e = .yes ∧ i.ordered.through p.booked = true ∧
    x.m.date.earlier p.booked = true ∧ p.number = x.former ∧
    p.fromParty = x.m.debtor ∧ p.received = true ∧
    (r = .eitherPart ↔ Mail.sequenceOK ⟨.writing,ls,[]⟩ x.m p.booked=true ∧ ¬ Mail.seen ⟨.writing,ls,[]⟩ p.booked x.m = true) := by
  cases d : place x t with
  | none => simp [statement,d] at h
  | some s =>
    simp [statement,d,guard] at h
    obtain ⟨k,rfl,_⟩ := h
    have u := ((place_iff ..).mp d).2.2.1
    simp only [linked,Bool.and_eq_true,beq_iff_eq,and_assoc] at k
    obtain ⟨a,_,_,_,_,b,c,g,_,_,_,_,_,_,m,_,_,l⟩ := k
    have ne : p.number ≠ x.current := by rw [b];exact u
    exact ⟨a,c,g,b,m,l,by rw [risk];simp [ne]⟩

open Cession.Trials Mail.Trials Bank.Tests
def sample (k : Nat) (ls : List Mail.Letter) (e := Evidence.yes) (d := Moment.mk 9 2) :=
  let i := {remit with ordered:=⟨5,k⟩,number:=110,amount:=100}
  let p := {Bank.Tests.former with amount:=100,booked:=d}
  ((review share i p endDay tariff .paragraph (inbox ls .writing)).isSome,
    (statement share i p endDay e ls).map fun z => (z.1,z.2.map Range.effective))

theorem differences :
    sample 0 [] = (false,some (.eitherPart,some 100)) ∧
    sample 1 [] = (false,some (.eitherPart,some 100)) ∧
    sample 2 [] = (true,some (.eitherPart,some 100)) ∧
    sample 0 [letter m 3 9 1] = (false,some (.retained,some 60)) ∧
    sample 0 [letter m 3 9 1 false] = (false,some (.eitherPart,some 100)) ∧
    sample 0 [letter m 3 9 2] = (false,some (.timingOpen,none)) ∧
    sample 0 [letter m 3 9 3] = (false,some (.eitherPart,some 100)) ∧
    sample 0 [] .unknown = (false,none) ∧ sample 0 [] .yes ⟨5,1⟩ = (false,none) := by
  repeat' first | apply And.intro | rfl
end Dogma.Cession.Bank.Whole.Transit

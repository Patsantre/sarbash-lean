import Dogma.JoinedRule
set_option autoImplicit false

namespace Dogma.Joined.Events




def counterBook (f : Events) (p : Plan) : Windup.Book :=
  ⟨{(f.opposing p).b with units:=f.other.amount-f.actual p},f.closing,[]⟩

def ending (f : Events) (p : Plan) :=
  Windup.writeOff (f.counterBook p) .creditor f.closing.when f.observed f.other.retained

theorem anotherSide (f : Events) (h : f.Admissible) (p : Plan) :
    f.ending p=some (f.other.amount-f.actual p) := by
  obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := h.2.1
  obtain ⟨retained,_,owner,obligor⟩ := h.2.2.2.2.2.2
  have apart : f.other.owner≠f.other.obligor := by
    rw [owner]
    rcases obligor with m|m
    · rw [m];exact (f.parties h).1
    · rw [m];exact (f.parties h).2.1
  rw [ending,Windup.ceased]
  exact ⟨⟨apart,.nil,(fun _ e => by cases e)⟩,d.trans owner.symm,f.closed h,retained,
    0,.start,Nat.sub_zero _⟩

theorem sameClosure (f : Events) (h : f.Admissible) (p : Plan) :
    (f.closingBook p).entry=(f.counterBook p).entry ∧
    (f.closingBook p).obligation.debtor=(f.counterBook p).obligation.creditor ∧
    (f.closingBook p).obligation.debtor=f.closing.entity ∧
    f.actual p+(f.ending p).getD 0=f.other.amount := by
  obtain ⟨_,_,_,_,_,_,_,_,d,_⟩ := h.2.1
  refine ⟨rfl,h.2.2.2.2.2.2.2.2.1.symm,d.symm,?_⟩
  rw [f.anotherSide h,Option.getD_some]
  exact (f.noDuplicate p).2.1
end Dogma.Joined.Events

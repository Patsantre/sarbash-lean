import Dogma.CessionFiction
import Dogma.CessionEntirePayment
set_option autoImplicit false
namespace Dogma.Cession.Bank.Whole

theorem previously (b t m) : earlier b t m=true ↔ Mail.priorDelivery b t m=true := by
  change _ ↔ Mail.Fiction.priorLetter b t m=true
  rw [earlier_iff, Mail.Fiction.prior_iff]
  constructor
  · rintro ⟨x,j,⟨c,d,r,s,_⟩,e,z,h⟩
    obtain rfl := Option.some.inj (z.symm.trans r)
    exact ⟨x,j,c,e,z,s,h⟩
  · rintro ⟨x,j,c,d,r,s,h⟩
    exact ⟨x,j,⟨c,d,r,s,by simp [Moment.through,h]⟩,d,r,h⟩

theorem timing (x p b) :
    mode x p b=.timingOpen ↔ Mail.unresolved b p.booked [x.m] (p.number==x.current)=true := by
  have k : Mail.collision b p.booked [x.m]=true → Mail.seen b p.booked x.m=true := by
    intro h
    obtain ⟨m,j,l,d,g,_⟩ := (Mail.tie_iff ..).1 h
    simp at j
    subst m
    exact (Mail.notified ..).2 ⟨l,d,g⟩
  have u := Mail.firstOnly b p.booked x.m
  simp only [Mail.undecided,← Bool.eq_iff_iff.mpr (previously b p.booked x.m)] at u
  simp only [Mail.unresolved,Mail.oneDate,Mail.datesIn,List.all_cons,List.all_nil,Bool.and_true,
    List.any_cons,List.any_nil,Bool.or_false,Mail.undecided,← Bool.eq_iff_iff.mpr (previously b p.booked x.m)]
  unfold mode
  cases _a : Mail.sequenceOK b x.m p.booked <;> by_cases y : p.number=x.current <;>
    simp [y]
  cases e : earlier b p.booked x.m <;> cases w : Mail.collision b p.booked [x.m] <;>
    simp [e,w] at k u ⊢ <;> simp_all



theorem shared (x i p t a v b z) (h : examine x i p t a v b=some z) :
    z.statement=none ↔ mode x p b=.timingOpen := by
  obtain ⟨s,e,_,k,rfl⟩ := (examine_iff ..).mp h
  obtain ⟨_,_,_,rfl⟩ := (credited_iff ..).mp k
  rw [timing]
  cases w : Mail.unresolved b p.booked [x.m] (p.number==x.current) <;> simp [report,w]
end Dogma.Cession.Bank.Whole

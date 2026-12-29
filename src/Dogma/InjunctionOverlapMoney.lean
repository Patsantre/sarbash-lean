import Dogma.InjunctionOverlap
set_option autoImplicit false
namespace Dogma.Injury.Restraint.Decision.Incident.Crossing

def Entitled (t : EvidenceOf) (b : Book) (x : Case) (a : Sheet) (z : Account) :=
  Filed b a ∧ Facts t x a ∧ Trace.Admissible (b.paid.filter fun p => p.time.through x.filed) ∧
  Redress.Interest (seenAct t x a) x.filed a.loss ∧ a.loss.id≠(seenAct t x a).debt.key ∧
  ∃ n, Received (Redress.newDuty (seenAct t x a) a.loss) x.filed (losses b x a) n ∧ Balances a.loss.units n z

theorem cash_iff (t b x a z) : recover t b x a=some z ↔ Entitled t b x a z := by
  simp only [recover,bind,Option.bind_eq_some]
  by_cases h : (indexed b a && verified t x a && Trace.ordered
    (b.paid.filter fun p => p.time.through x.filed)) = true
  · rw [if_pos h]
    simp only [bind,Option.bind_eq_some,Redress.cause,Option.some.injEq,balance_iff]
    have k := h
    simp only [Bool.and_eq_true,indexed_iff,verified_iff,Trace.ordered_iff] at k
    constructor
    · rintro ⟨d,⟨p,_,n,rfl⟩,u⟩
      exact ⟨k.1.1,k.1.2,k.2,p,n,u⟩
    · rintro ⟨_,_,_,p,n,u⟩
      exact ⟨_,⟨p,True.intro,n,rfl⟩,u⟩
  · rw [if_neg h]
    simp only [Bool.and_eq_true,indexed_iff,verified_iff,Trace.ordered_iff] at h
    constructor
    · intro bad
      cases bad
    · intro k
      exact False.elim (h ⟨⟨k.1,k.2.1⟩,k.2.2.1⟩)

theorem together (t b r x p a o z) : review t b r x p a=(some o,some z) ↔
    Relief b r x p o ∧ Entitled t b x a z := by
  simp only [review,Prod.mk.injEq,order_iff,cash_iff]

theorem time (b x a z) (h : recover .throughout b x a=some z) :
    x.first.through a.loss.atTime=true ∧ a.signal.first.through a.loss.atTime=true ∧
    a.loss.atTime.through x.filed=true := by
  have e := ((cash_iff ..).mp h).2.2.2.1.2.1
  rw [Moment.inside,Bool.and_eq_true,during] at e
  exact ⟨e.1.1,e.1.2,e.2⟩

theorem sameDebt (t u b x y a d w z) (q : recover t b x a=some w)
    (r : recover u b y d=some z) (p : Item Delivery)
    (e : (Redress.newDuty (seenAct t x a) a.loss).direct p=true)
    (g : (Redress.newDuty (seenAct u y d) d.loss).direct p=true) : a=d :=
  oneLoss b _ _ ((cash_iff ..).mp q).1 ((cash_iff ..).mp r).1
    (((direct_iff ..).mp e).2.1.symm.trans ((direct_iff ..).mp g).2.1)

theorem noChange (t u b r x p a ps) :
    (review t {b with paid:=ps} r x p a).1=(review u b r x p a).1 := rfl

theorem sameStart (s : Again.Suit) (e : Again.Episode) (a : Sheet)
    (f : a.signal=ofLot s e) (g : e.dutyAt=duty s.terms) :
    seenAct .throughout (titleOf s) a=incident s.terms e.lot := by
  simp only [seenAct,f,start,titleOf,ofLot,incident,g]

end Dogma.Injury.Restraint.Decision.Incident.Crossing

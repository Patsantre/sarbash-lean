import Dogma.HeirDates
set_option autoImplicit false

namespace Dogma.Personal.Transfer.Heirs.HeirPortion.Dates
open Promise
open History (Line Amounts)

def audit (a : Input) :=
  let h := a.h
  History.qualified (opening h) && companion a &&
  Trace.ordered (History.cash h) && EventKeys.disjoint (History.earlier h) (History.cash h) &&
  replay a ⟨0,0⟩ h.book == some h.entries &&
  decide (History.fromDebtor h + (History.prior h).here ≤ h.main.source.debt.units) &&
  spending h.cover (charged a (History.prior h))

structure Valid (a : Input) : Prop where
  initial : Initial a.h
  second : Companion a
  ordered : Trace.Admissible (History.cash a.h)
  distinct : ∀ d ∈ History.earlier a.h, ∀ e ∈ History.cash a.h, d.uid ≠ e.uid
  records : a.h.entries.map History.original = a.h.book
  payments : VerifiedAt a
  funded : History.fromDebtor a.h + (History.prior a.h).here ≤ a.h.main.source.debt.units
  spent : Spending a.h.cover (charged a (History.prior a.h))

theorem audit_iff (a) : audit a = true ↔ Valid a := by
  simp only [audit,Bool.and_eq_true,initial_iff,companion_iff,Trace.ordered_iff,
    EventKeys.disjoint_iff,beq_iff_eq,book_iff,decide_eq_true_eq,spending_iff,and_assoc]
  exact ⟨fun ⟨i,s,t,d,r,p,f,c⟩ => ⟨i,s,t,d,r,p,f,c⟩,
    fun k => ⟨k.initial,k.second,k.ordered,k.distinct,k.records,k.payments,k.funded,k.spent⟩⟩


theorem extendsOld (a) (ok : Current a) : Valid a := by
  refine ⟨ok.initial,ok.second,ok.ordered,ok.distinct,ok.records,?_,ok.funded,ok.spent⟩
  intro xs j ys e
  exact (posting_iff ..).mp (oldStep _ _ _ _ ((posting_iff ..).mpr (ok.payments xs j ys e)))

theorem earlierPayment (a xs j ys) (ok : Valid a) (atStep : a.h.entries = xs ++ j :: ys) :
    let u := History.tally a.h.main.source.debt.key xs
    let e := Single.original j
    let k := j.delivery.what.forKey
    ∃ b d w z, locate a k = some b ∧ b.source.defaultAt = some d ∧
      a.h.start.earlier e.time = true ∧ d.earlier e.time = true ∧ e.time.through a.h.cut = true ∧
      let c := applied a u b
      let x := balanceAt a u b
      Single.process c x b.terms (point a k) e.time e = some (w,z) ∧
      j.basis = c.guaranty.id ∧ e.what.giver = c.guaranty.surety ∧
      e.what.recipient = b.source.debt.creditor ∧
      z.successor = {b.source.debt with creditor := c.guaranty.surety, units := j.attributed} ∧
      z.date = e.time ∧ z.terms = b.terms ∧
      j.attributed + w.excessP = e.what.units ∧ j.attributed + z.held = x.due ∧
      Law (Single.fund c x b.terms e w) e.time := by
  let u := History.tally a.h.main.source.debt.key xs
  have step : post a u (History.original j) = some j := (posting_iff ..).mpr (ok.payments xs j ys atStep)
  obtain ⟨b,d,w,z,l,src,lo,late,cut,run,id⟩ := window _ _ _ _ step
  have q : j.attributed = z.successor.units := congrArg Cession.Receipt.attributed id
  obtain ⟨key,_,giver,toK,_,sum,_,rest,_⟩ := Single.credited _ _ _ _ _ _ _ _ run
  obtain ⟨bond,terms,date,_⟩ := Single.identity _ _ _ _ _ _ _ _ run
  have debt : (balanceAt a u b).principal = b.source.debt := by
    unfold balanceAt
    split <;> rfl
  rw [debt] at toK bond
  have law := ((title ..).mp ((Transfer.together ..).mpr ((Single.trace ..).mp run).2.2)).1
  refine ⟨b,d,w,z,l,src,lo,late,cut,run,key,giver,toK,?_,date,terms,?_,?_,law⟩
  · rw [q]; exact bond
  · rw [q]; exact sum
  rw [q,Nat.add_comm]; exact rest

def demandAt (a : Input) :=
  if audit a then recover a.h.cover (History.net a.h) a.h.cut else none

theorem demandAt_iff (a r) : demandAt a = some r ↔
    Valid a ∧ Within a.h.cover (History.net a.h) a.h.cut ∧
    0 < History.maximum a.h ∧ r = History.Writ a.h (History.maximum a.h) := by
  cases c : audit a <;> simp [demandAt,c,← audit_iff,recover_iff]
  intro _; rfl

def passAt (a : Input) (p : Mortal.Profile) (t : Moment) (k : Key) (e : Item Delivery) :=
  if audit a && fresh a t e && History.clear a.h p t k e then
    Single.process a.h.cover (History.net a.h) a.h.main.terms a.h.cut t e
  else none

theorem cash_iff (a p t k e w z) : passAt a p t k e = some (w,z) ↔
    Valid a ∧ Fresh a t e ∧ History.Clear a.h p t k e ∧
    Single.process a.h.cover (History.net a.h) a.h.main.terms a.h.cut t e = some (w,z) := by
  cases m : audit a <;> cases n : fresh a t e <;> cases r : History.clear a.h p t k e <;>
    simp [passAt,← audit_iff,← fresh_iff,← History.clear_iff,m,n,r]


def Payable (a : Input) (p : Mortal.Profile) (t : Moment) (k : Key) (e : Item Delivery) :=
  let h := a.h
  Valid a ∧ Fresh a t e ∧ History.Clear h p t k e ∧
  Within h.cover (History.net h) h.cut ∧ 0 < History.maximum h ∧
  History.Proper h.cover (History.net h) h.main.terms h.cut t e
    (History.Writ h (History.maximum h))

theorem passAt_iff (a p t k e w z) : passAt a p t k e = some (w,z) ↔
    Payable a p t k e ∧
    History.figures (History.net a.h) a.h.main.terms e
      (History.Writ a.h (History.maximum a.h)) = (w,z) := by
  rw [cash_iff,History.document_iff]
  constructor
  · rintro ⟨c,f,b,r,q,v,g⟩
    obtain ⟨i,m,rfl⟩ := (recover_iff ..).mp q
    exact ⟨⟨c,f,b,i,m,v⟩,g⟩
  rintro ⟨⟨c,f,b,i,m,v⟩,g⟩
  exact ⟨c,f,b,_,(recover_iff ..).mpr ⟨i,m,rfl⟩,v,g⟩



def answer (a : Input) (p : Mortal.Profile) (f : Option File)
    (t : Moment) (k : Key) (e : Item Delivery) : History.Answer :=
  let h := a.h
  let result := passAt a p t k e
  ⟨History.barred h (History.target h),demandAt a,result,
    f.bind fun g => if g.shape = p then
      if History.filed h g then result.map (fun y => History.accountOf h g e y.1 y.2)
      else none
    else none⟩

theorem barredAt_iff (a p f t k e) :
    (answer a p f t k e).barred = true ↔ History.Linked a.h := by
  simp [answer,History.barred_iff]

theorem withoutInventory (a p f g t k e) :
    let x := answer a p f t k e
    let y := answer a p g t k e
    x.barred = y.barred ∧ x.request = y.request ∧ x.title = y.title :=
  ⟨rfl,rfl,rfl⟩

theorem record_iff (a p f t k e y) : (answer a p f t k e).detail = some y ↔
    ∃ g w z, f = some g ∧ g.shape = p ∧ History.Inventory a.h g ∧
      passAt a p t k e = some (w,z) ∧ History.accountOf a.h g e w z = y := by
  have inv (g w z) (ok : passAt a p t k e = some (w,z)) :
      History.filed a.h g = true ↔ History.Inventory a.h g :=
    History.filed_iff (opening a.h) g ((History.qualified_iff _).mp
      ((initial_iff _).mpr ((cash_iff ..).mp ok).1.initial))
  constructor
  · intro ok
    cases f with
    | none => cases ok
    | some g =>
      change (if g.shape = p then
        if History.filed a.h g then (passAt a p t k e).map
          (fun q => History.accountOf a.h g e q.1 q.2) else none else none) = some y at ok
      split at ok
      · rename_i eq
        split at ok
        · rename_i file
          obtain ⟨⟨w,z⟩,r,s⟩ := Option.map_eq_some'.mp ok
          exact ⟨g,w,z,rfl,eq,(inv _ _ _ r).mp file,r,s⟩
        cases ok
      cases ok
  rintro ⟨g,w,z,rfl,rfl,v,r,rfl⟩
  simp [answer,(inv _ _ _ r).mpr v,r]




theorem preserves (a p f t k e) (ok : Current a) :
    answer a p f t k e = assess a p f t k e := by
  have c : audit a = check a := ((audit_iff _).mpr (extendsOld _ ok)).trans
    ((check_iff _).mpr ok).symm
  simp only [answer,assess,demandAt,ask,passAt,move,c]

end Dogma.Personal.Transfer.Heirs.HeirPortion.Dates

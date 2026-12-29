import Dogma.HeirDatesBounds





set_option autoImplicit false
namespace Dogma.Personal.Transfer.Heirs.HeirBefore
open Promise HeirPortion
open History (Line Amounts)

structure Ticket where
  a : Input
  shape : Mortal.Profile
  time : Moment
  key : Key
  pay : Item Delivery



def source (h : History.Input) :=
  h.cover.guaranty.route == .solidary &&
  h.main.source.debt.debtor == h.cover.guaranty.debtor &&
  h.main.source.debt.creditor == h.cover.guaranty.creditor &&
  h.direct == History.earlier h &&
  Receipts.matchesDebt h.main.source h.currency h.cut h.direct &&
  h.direct.all (fun d => d.time.through h.start && d.time.earlier h.notice.event.happened)

def Source (h : History.Input) :=
  h.cover.guaranty.route = .solidary ∧
  h.main.source.debt.debtor = h.cover.guaranty.debtor ∧
  h.main.source.debt.creditor = h.cover.guaranty.creditor ∧
  h.direct = History.earlier h ∧ Receipts.History h.main.source h.currency h.cut h.direct ∧
  ∀ d ∈ h.direct, d.time.through h.start = true ∧ d.time.earlier h.notice.event.happened = true

theorem source_iff (h) : source h = true ↔ Source h := by
  simp only [source,Source,Bool.and_eq_true,beq_iff_eq,Receipts.check,List.all_eq_true,and_assoc]

def partner (a : Input) :=
  match a.h.second with
  | none => a.otherD.isEmpty && a.separate.isNone
  | some b =>
    source (other a b) && instruments a b &&
    decide (paidD a b + (History.prior a.h).other ≤ b.source.debt.units) &&
    EventKeys.disjoint a.otherD (a.h.direct ++ History.cash a.h)

def Partner (a : Input) :=
  match a.h.second with
  | none => a.otherD = [] ∧ a.separate = none
  | some b =>
    Source (other a b) ∧ Instruments a b ∧
    paidD a b + (History.prior a.h).other ≤ b.source.debt.units ∧
    ∀ d ∈ a.otherD, ∀ e ∈ a.h.direct ++ History.cash a.h, d.uid ≠ e.uid

theorem partner_iff (a) : partner a = true ↔ Partner a := by
  cases s : a.h.second with
  | none => cases v : a.separate <;> cases u : a.otherD <;> simp [partner,Partner,s,u,v,List.isEmpty]
  | some b =>
    simp only [partner,Partner,s,Bool.and_eq_true,source_iff,instruments_iff _ _ s,
      decide_eq_true_eq,EventKeys.disjoint_iff,and_assoc]

def audit (a : Input) :=
  let h := a.h
  h.start.through h.cut && source h && partner a &&
  Trace.ordered (History.cash h) && EventKeys.disjoint h.direct (History.cash h) &&
  Dates.replay a ⟨0,0⟩ h.book == some h.entries &&
  decide (History.fromDebtor h + (History.prior h).here ≤ h.main.source.debt.units) &&
  spending h.cover (used a)

structure Book (a : Input) : Prop where
  start : a.h.start.through a.h.cut = true
  first : Source a.h
  second : Partner a
  ordered : Trace.Admissible (History.cash a.h)
  distinct : ∀ d ∈ a.h.direct, ∀ e ∈ History.cash a.h, d.uid ≠ e.uid
  originals : a.h.entries.map History.original = a.h.book
  steps : Dates.VerifiedAt a
  funded : History.fromDebtor a.h + (History.prior a.h).here ≤ a.h.main.source.debt.units
  spent : Spending a.h.cover (used a)

theorem audit_iff (a) : audit a = true ↔ Book a := by
  simp only [audit,Bool.and_eq_true,source_iff,partner_iff,Trace.ordered_iff,
    EventKeys.disjoint_iff,beq_iff_eq,Dates.book_iff,decide_eq_true_eq,spending_iff,and_assoc]
  exact ⟨fun ⟨s,i,b,t,d,r,p,f,c⟩ => ⟨s,i,b,t,d,r,p,f,c⟩,
    fun v => ⟨v.start,v.first,v.second,v.ordered,v.distinct,v.originals,v.steps,v.funded,v.spent⟩⟩



def fill (a : Input) : Option Input :=
  (Dates.replay a ⟨0,0⟩ a.h.book).map fun js => {a with h := {a.h with entries := js}}

theorem recheck (a b) (h : fill a = some b) :
    b.h.entries.map History.original = b.h.book ∧ Dates.VerifiedAt b := by
  obtain ⟨js,run,rfl⟩ := Option.map_eq_some'.mp h
  rw [← Dates.book_iff]
  have same := Dates.independent a ⟨0,0⟩ a.h.book js a.h.cover.spent
    ((a.separate.getD a.h.cover).spent)
  cases a with
  | mk h xs c => cases c <;> exact same.trans run



theorem previous (a xs j ys) (v : Book a) (atRow : a.h.entries = xs ++ j :: ys) :
    let u := History.tally a.h.main.source.debt.key xs
    let e := Single.original j
    let k := j.delivery.what.forKey
    ∃ b d w z, locate a k = some b ∧ b.source.defaultAt = some d ∧
      a.h.start.earlier e.time = true ∧ d.earlier e.time = true ∧ e.time.through a.h.cut = true ∧
      let c := applied a u b
      let x := balanceAt a u b
      Single.process c x b.terms (Dates.point a k) e.time e = some (w,z) ∧
      j.basis = c.guaranty.id ∧ e.what.giver = c.guaranty.surety ∧
      e.what.recipient = b.source.debt.creditor ∧
      z.successor = {b.source.debt with creditor := c.guaranty.surety, units := j.attributed} ∧
      z.date = e.time ∧ z.terms = b.terms ∧
      j.attributed = min (amount (prepare c x (Dates.point a k)) x.due) e.what.units ∧
      j.attributed + w.excessP = e.what.units ∧ j.attributed + z.held = x.due ∧
      Law (Single.fund c x b.terms e w) e.time := by
  let u := History.tally a.h.main.source.debt.key xs
  have step : Dates.post a u (History.original j) = some j :=
    (posting_iff ..).mpr (v.steps xs j ys atRow)
  obtain ⟨b,d,w,z,l,src,lo,late,cut,run,id⟩ := Dates.window _ _ _ _ step
  have q : j.attributed = z.successor.units := congrArg Cession.Receipt.attributed id
  obtain ⟨key,_,giver,toK,_,sum,_,rest,_⟩ := Single.credited _ _ _ _ _ _ _ _ run
  obtain ⟨bond,terms,date,_⟩ := Single.identity _ _ _ _ _ _ _ _ run
  have debt : (balanceAt a u b).principal = b.source.debt := by
    unfold balanceAt
    split <;> rfl
  rw [debt] at toK bond
  have law := ((title ..).mp ((Transfer.together ..).mpr ((Single.trace ..).mp run).2.2)).1
  refine ⟨b,d,w,z,l,src,lo,late,cut,run,key,giver,toK,?_,date,terms,?_,?_,?_,law⟩
  · rw [q]; exact bond
  · rw [q]; exact Single.proceeds _ _ _ _ _ _ _ _ run
  · rw [q]; exact sum
  rw [q,Nat.add_comm]; exact rest

theorem oldBarrier (a xs j ys) (v : Dates.Valid a) (atRow : a.h.entries = xs ++ j :: ys) :
    a.h.notice.event.happened.earlier j.delivery.time = true := by
  obtain ⟨_,_,_,_,_,_,early,_⟩ := Dates.earlierPayment _ _ _ _ v atRow
  have d := v.initial.2.2.1
  change a.h.start.earlier j.delivery.time = true at early
  rw [Moment.before_iff] at early ⊢
  rw [Moment.through_iff] at d
  omega

def ask (a : Input) :=
  if audit a then recover a.h.cover (History.net a.h) a.h.cut else none

theorem ask_iff (a r) : ask a = some r ↔
    Book a ∧ Within a.h.cover (History.net a.h) a.h.cut ∧
    0 < History.maximum a.h ∧ r = History.Writ a.h (History.maximum a.h) := by
  cases c : audit a <;> simp [ask,c,← audit_iff,recover_iff]
  intro _; rfl

def transfer (s : Ticket) :=
  let h := s.a.h
  if audit s.a && HeirPortion.fresh s.a s.time s.pay &&
     History.clear h s.shape s.time s.key s.pay then
    Single.process h.cover (History.net h) h.main.terms h.cut s.time s.pay
  else none

def Facts (s : Ticket) :=
  let h := s.a.h
  Book s.a ∧ Fresh s.a s.time s.pay ∧ History.Clear h s.shape s.time s.key s.pay ∧
  Within h.cover (History.net h) h.cut ∧ 0 < History.maximum h ∧
  History.Proper h.cover (History.net h) h.main.terms h.cut s.time s.pay
    (History.Writ h (History.maximum h))

theorem process_iff (s w z) : transfer s = some (w,z) ↔
    Book s.a ∧ Fresh s.a s.time s.pay ∧ History.Clear s.a.h s.shape s.time s.key s.pay ∧
    Single.process s.a.h.cover (History.net s.a.h) s.a.h.main.terms s.a.h.cut
      s.time s.pay = some (w,z) := by
  cases c : audit s.a <;> cases f : HeirPortion.fresh s.a s.time s.pay <;>
    cases l : History.clear s.a.h s.shape s.time s.key s.pay <;>
    simp [transfer,← audit_iff,← fresh_iff,← History.clear_iff,c,f,l]



theorem transfer_iff (s w z) :
    let h := s.a.h
    let q := min (History.maximum h) s.pay.what.units
    transfer s = some (w,z) ↔ Facts s ∧
      w = ⟨⟨due s.a - q,History.maximum h - q⟩,0,s.pay.what.units - q⟩ ∧
      z = ⟨due s.a - q,{h.main.source.debt with creditor := h.cover.guaranty.surety, units := q},h.main.terms,s.pay.time⟩ := by
  intro h q
  rw [process_iff,History.document_iff]
  constructor
  · rintro ⟨c,f,l,r,rc,v,g⟩
    obtain ⟨i,m,rfl⟩ := (recover_iff ..).mp rc
    exact ⟨⟨c,f,l,i,m,v⟩,Prod.mk.inj g.symm⟩
  rintro ⟨⟨c,f,l,i,m,v⟩,rfl,rfl⟩
  exact ⟨c,f,l,_,(recover_iff ..).mpr ⟨i,m,rfl⟩,v,rfl⟩

theorem portion (a cash q left extra) (v : Book a) :
    Portion a cash q left extra ↔
      q = min (History.maximum a.h) cash ∧ q + left = due a ∧ q + extra = cash := by
  have spent := v.spent.1
  have bound := v.funded
  cases cap : ceiling a with
  | none => simp [Portion,cap,HeirPortion.unlimited _ cap,due,History.due]; omega
  | some l =>
    have lim := v.spent.2 l cap
    simp [Portion,cap,History.ownLimit _ l cap,due,History.due]
    omega

theorem amount_iff (s q left extra) :
    (∃ w z, transfer s = some (w,z) ∧ z.successor.units = q ∧
      z.held = left ∧ w.excessP = extra) ↔
    Facts s ∧ Portion s.a s.pay.what.units q left extra := by
  constructor
  · rintro ⟨w,z,run,rfl,rfl,rfl⟩
    obtain ⟨v,_,_,p⟩ := (process_iff ..).mp run
    obtain ⟨_,_,_,_,_,ex,_,sum,_⟩ := Single.credited _ _ _ _ _ _ _ _ p
    exact ⟨((transfer_iff ..).mp run).1,(portion _ _ _ _ _ v).mpr
      ⟨Single.proceeds _ _ _ _ _ _ _ _ p,Nat.add_comm .. |>.trans sum,ex⟩⟩
  rintro ⟨f,m⟩
  obtain ⟨rfl,b,d⟩ := (portion _ _ _ _ _ f.1).mp m
  refine ⟨_,_,(transfer_iff ..).mpr ⟨f,rfl,rfl⟩,rfl,?_,?_⟩
  · change due s.a - min (History.maximum s.a.h) s.pay.what.units = left
    omega
  change s.pay.what.units - min (History.maximum s.a.h) s.pay.what.units = extra
  omega

theorem same (s : Ticket) (v : Book s.a) (o : Dates.Valid s.a) (f : Option File) :
    let y := Dates.answer s.a s.shape f s.time s.key s.pay
    ask s.a = y.request ∧ transfer s = y.title := by
  have c := (audit_iff _).mpr v
  have u := (Dates.audit_iff _).mpr o
  simp only [ask,transfer,Dates.answer,Dates.demandAt,Dates.passAt,c,u,and_self]

end Dogma.Personal.Transfer.Heirs.HeirBefore

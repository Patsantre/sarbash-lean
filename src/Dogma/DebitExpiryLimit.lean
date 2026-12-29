import Dogma.DebitExpiryTerm



set_option autoImplicit false
namespace Dogma.DebitExpiry
open Secondary Secondary.Means Secondary.Means.Instant
open Secondary.Means.Instant.Presentation Offset

variable {b : Book} {v : View} {a : Docket} {d : Presentation.Demand}
  {i : Tried.File} {c : Choice} {r : Tried.Reading}

theorem Book.link (h : (c,r) ∈ b.readings v a d i) :
    Add.here v (b.current a) d.time c = some r.second ∧
    b.answer v a d = some r.aggregate := by
  exact ((explain_iff ..).mp ((check_iff ..).mp ((membership ..).mp h)).2.2).2.2.2

theorem Book.limits_iff (h : (c,r) ∈ b.readings v a d i) (n : Nat) :
    r.second.maySeek.allows n = true ↔ Permitted v (b.current a) d.time c n := by
  have row := (link h).1
  obtain ⟨rows,k,u⟩ := (Tried.record ..).mp row
  rw [← correspondence _ _ _ _ k]
  constructor
  · exact fun p => ⟨_,u,p⟩
  · rintro ⟨x,m,p⟩
    have e := Option.some.inj (((Tried.record ..).mpr ⟨rows,k,m⟩).symm.trans row)
    exact e ▸ p



def Book.supports (book : Book) (view : View) (file : Docket) (askFor : Presentation.Demand)
    (paper : Tried.File) (choice : Choice) :=
  (book.readings view file askFor paper).any fun row =>
    row.1 == choice && Triangle.reaches row.2.second askFor

theorem Book.supports_iff (book : Book) (view file askFor paper choice) :
    book.supports view file askFor paper choice = true ↔
    book.cited.InScope paper.before.order ∧ book.cited.issued.permit = .yes ∧
    (∃ x, Slice view (Tried.earlier file paper) paper.instruction.time (prior choice) x ∧
      Failed file askFor paper x) ∧ Related file askFor paper ∧ Linked file askFor ∧
    (∃ rows, consult view (book.current file) askFor.time = some rows ∧ NoGap rows) ∧
    ∃ n, Permitted view (book.current file) askFor.time choice n ∧ askFor.what.amount ≤ n := by
  rw [supports,List.any_eq_true]
  constructor
  · rintro ⟨⟨u,r⟩,h,z⟩
    obtain ⟨eq,ok⟩ := Bool.and_eq_true _ _ |>.mp z
    have e : u = choice := (beq_iff_eq ..).mp eq
    subst u
    obtain ⟨good,yes,x,f,k,_,l,rows,j,g,_⟩ := (readings_iff ..).mp h
    obtain ⟨n,p,le⟩ := (Triangle.canAsk ..).mp ok
    exact ⟨good,yes,⟨_,x,f⟩,k,l,⟨rows,j,g⟩,n,(limits_iff h n).mp p,le⟩
  · rintro ⟨good,yes,⟨x,f,fail⟩,k,l,⟨rows,j,g⟩,n,p,le⟩
    obtain ⟨y,m,q⟩ := (correspondence _ _ _ _ j _ _).mpr p
    have second := (slice_iff ..).mp ((Tried.record ..).mpr ⟨_,j,m⟩)
    refine ⟨(choice,⟨x,y,Evidence.conclude (allAmounts rows) (answerAt askFor.what.amount)⟩),
      (readings_iff ..).mpr ⟨good,yes,f,fail,k,second,l,rows,j,g,rfl⟩,?_⟩
    simp only [beq_self_eq_true, Bool.true_and]
    exact (Triangle.canAsk ..).mpr ⟨n,q,le⟩

theorem Book.balance (h : (c,r) ∈ b.readings v a d i) :
    r.first.booked.principalLeft + (r.first.booked.cash + r.first.booked.net) =
      a.facts.principal.b.units ∧
    r.second.booked.principalLeft + (r.second.booked.cash + r.second.booked.net) =
      a.facts.principal.b.units ∧
    r.second.canDebit =
      if c.accessNow then min r.second.booked.principalLeft a.bank.funds.amount else 0 := by
  obtain ⟨_,_,x,_,rel,y,_⟩ := (readings_iff ..).mp h
  obtain ⟨_,j,m⟩ := (Tried.record ..).mp ((slice_iff ..).mpr x)
  obtain ⟨_,k,n⟩ := (Tried.record ..).mp ((slice_iff ..).mpr y)
  refine ⟨(Instant.intact _ _ _ _ j _ _ m).1,(Instant.intact _ _ _ _ k _ _ n).1,?_⟩
  obtain ⟨_,own,_,_,_,_,_,eq⟩ := y
  have bankOk : (currentBank (b.current a).bank d.time &&
      correct (b.current a).facts.principal.b (b.current a).bank) = true :=
    (bank_iff ..).mpr rel.2.2
  rw [←eq]
  simp only [report,observed,debit,bankOk,own,Bool.true_and]
  rfl

private theorem full (how : Means.Reading) (o u funds bound n : Nat) (le : u ≤ o) :
    (amounts how o o u 0 funds bound).allows n = true ↔
    min bound (access how (o-u) funds) = n := by
  rw [amounts_iff _ _ _ _ _ _ _ _ (Nat.le_refl _) le]
  constructor
  · rintro ⟨x,k,t,m,e⟩
    have hx : x = o-u := by
      rw [← path_iff] at t
      simp only [Means.path,decide_eq_true_eq] at t
      omega
    have hk : k = 0 := by simp [admissible] at m; omega
    simpa [hx,hk,union] using e
  · intro e
    refine ⟨o-u,0,?_,by simp [admissible],by simpa [union] using e⟩
    rw [← path_iff]
    simp only [Means.path,decide_eq_true_eq]
    omega



def ceiling (v : View) (a : Docket) (c : Choice) (left : Nat) :=
  min a.relation.bound (access v.treatment left
    (if c.accessNow then min left a.bank.funds.amount else 0))

theorem Book.ceiling_iff (h : (c,r) ∈ b.readings v a d i)
    (all : r.second.refusedOrLate = a.facts.principal.b.units)
    (noOffset : r.second.canOffset = 0) (n : Nat) :
    r.second.maySeek.allows n = true ↔
      ceiling v a c r.second.booked.principalLeft = n := by
  have bank := (balance h).2.2
  obtain ⟨_,_,_,_,_,⟨_,_,k,s,u,ok,q,eq⟩,_⟩ := (readings_iff ..).mp h
  have paid := (numeric v (b.current a) d.time c k s u
    ((Quota.account_iff ..).mpr ⟨ok,q⟩)).2.1
  rw [←eq] at bank all noOffset ⊢
  simp only [report] at bank all noOffset ⊢
  rw [all,noOffset,bank]
  exact full _ _ _ _ _ _ paid

theorem Book.request_iff (h : (c,r) ∈ b.readings v a d i)
    (all : r.second.refusedOrLate = a.facts.principal.b.units)
    (noOffset : r.second.canOffset = 0) :
    Triangle.reaches r.second d = true ↔
    d.what.amount ≤ ceiling v a c r.second.booked.principalLeft := by
  rw [Triangle.canAsk]
  simp only [ceiling_iff h all noOffset]
  simp



theorem Book.aggregate_iff (h : (c,r) ∈ b.readings v a d i)
    (unique : ∀ w, Known (b.current a) w → w = c) (z : Bool) :
    r.aggregate.allows z = true ↔
      ∃ n, r.second.maySeek.allows n = true ∧ answerAt d.what.amount n = z := by
  obtain ⟨row,e⟩ := link h
  have own := ((slice_iff ..).mp row).2.1
  change examine v (b.current a) d = some r.aggregate at e
  have good := (good_iff ..).mpr ((examine_iff ..).mp e).1
  have asked : ask v (b.current a) d.time d.what.amount = some r.aggregate := by
    simpa [examine,good] using e
  rw [answers _ _ _ _ _ asked]
  constructor
  · rintro (⟨_,w,_,k,no,_⟩|⟨w,n,p,q⟩)
    · rw [unique w k,own] at no
      cases no
    · rw [unique w p.1] at p
      exact ⟨n,(limits_iff h n).mpr p,q⟩
  · rintro ⟨n,p,q⟩
    exact Or.inr ⟨c,n,(limits_iff h n).mp p,q⟩

theorem Book.decision_iff (h : (c,r) ∈ b.readings v a d i)
    (unique : ∀ w, Known (b.current a) w → w = c)
    (all : r.second.refusedOrLate = a.facts.principal.b.units)
    (noOffset : r.second.canOffset = 0) :
    b.answer v a d = some .yes ↔
      d.what.amount ≤ ceiling v a c r.second.booked.principalLeft := by
  have yes (e : Evidence) : e = .yes ↔ e.allows true = true ∧ ¬ e.allows false = true := by
    cases e <;> decide
  rw [(link h).2, Option.some.injEq, yes, aggregate_iff h unique, aggregate_iff h unique]
  simp [ceiling_iff h all noOffset,answerAt]



theorem Book.afterStop {t : Moment} (h : (c,r) ∈ b.readings v a d i)
    (stop : b.cited.expires = some t ∨ b.cited.revoked = some t)
    (time : t.through d.time = true) (u : Choice) (k : Known (b.current a) u) :
    (b.additional a.bank.order).allows u.accessNow = true := by
  have whenDue := ((pair_iff ..).mp h).2.1.2.2.1
  have off : b.cited.right a.bank.order = .no :=
    Grant.stopped stop (by rw [whenDue]; exact time)
  obtain ⟨_,_,x,y,p,q,e⟩ := (known_iff ..).mp k
  rw [off] at p
  cases x
  · change y = u.accessNow at e
    exact e ▸ q
  · cases p

theorem Book.afterStop_iff {t : Moment} (h : (c,r) ∈ b.readings v a d i)
    (stop : b.cited.expires = some t ∨ b.cited.revoked = some t)
    (time : t.through d.time = true) (noOther : b.additional a.bank.order = .no)
    (facts : ∀ w, Fits a.facts w → w = c.path)
    (all : r.second.refusedOrLate = a.facts.principal.b.units)
    (noOffset : r.second.canOffset = 0) :
    r.second.canDebit = 0 ∧
    (b.answer v a d = some .yes ↔
      d.what.amount ≤ a.relation.bound ∧ d.what.amount ≤ r.second.booked.principalLeft) := by
  have closed (u : Choice) (k : Known (b.current a) u) : u.accessNow = false := by
    have p := afterStop h stop time u k
    rw [noOther] at p
    cases m : u.accessNow <;> simp [m,Evidence.allows] at p ⊢
  have off := closed c ((Add.oneReading ..).mp (link h).1).1
  have one (u : Choice) (k : Known (b.current a) u) : u = c := by
    have f := facts u.path k.1
    have e := (closed u k).trans off.symm
    cases u
    cases c
    simp_all only [Choice.mk.injEq, and_self]
  rw [(balance h).2.2, decision_iff h one all noOffset]
  simp [ceiling, off, (endpoints v.treatment r.second.booked.principalLeft 0).1, Nat.le_min]




structure Receipt where
  ground : Key
  posting : Key
  before : Bank
  order : Instruction
  deriving DecidableEq, Repr

def Receipt.entry (p : Receipt) : Register.Event :=
  let j := p.order
  ⟨p.posting,j.deal,j.time,.payment ⟨j.debt,j.debtor,j.creditor,.money j.currency,j.transferred⟩⟩



def Book.otherPayment (book : Book) (file : Docket) (q : Presentation.Demand)
    (paper : Tried.File) (p : Receipt) : Bool :=
  let j := p.order
  let debt := file.facts.principal.b
  book.other.any (fun g => g.number == p.ground && g.number != book.cited.number &&
    g.right p.before.order == .yes) &&
  p.before.order.permit == .yes && p.before.order.account == paper.before.order.account &&
  (currentBank p.before j.time && correct debt p.before) && matchesBank debt p.before j.time j &&
  paper.instruction.time.earlier j.time && j.time.earlier q.time &&
  decide (0 < j.transferred ∧ j.transferred ≤ j.presented ∧
    j.transferred ≤ p.before.funds.amount ∧ p.entry ∈ file.entries)

theorem Book.otherPayment_iff (book : Book) (file q paper p) :
    book.otherPayment file q paper p = true ↔
    (∃ g, book.other = some g ∧ g.number = p.ground ∧ g.number ≠ book.cited.number ∧
      g.InScope p.before.order ∧ g.issued.permit = .yes) ∧
    p.before.order.permit = .yes ∧ p.before.order.account = paper.before.order.account ∧
    DueFrom file.facts.principal.b p.before p.order.time ∧
    matchesBank file.facts.principal.b p.before p.order.time p.order = true ∧
    paper.instruction.time.earlier p.order.time = true ∧ p.order.time.earlier q.time = true ∧
    0 < p.order.transferred ∧ p.order.transferred ≤ p.order.presented ∧
    p.order.transferred ≤ p.before.funds.amount ∧ p.entry ∈ file.entries := by
  cases e : book.other <;>
    simp [otherPayment,e,Option.any,Grant.right_iff,← bank_iff,and_assoc]

end Dogma.DebitExpiry

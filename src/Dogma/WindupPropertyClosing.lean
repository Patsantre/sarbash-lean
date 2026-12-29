import Dogma.WindupEstateClosing






set_option autoImplicit false
namespace Dogma.Windup.Disposal
open Order (given requested)

abbrev Act := Item Delivery

structure Shift where
  book : Book
  law : Mandate
  noReserve : Evidence

structure Series where
  plan : Fund.Plan
  acts : List Act
  extra : Nat

structure File where
  entry : Entry
  c : Moment
  s : Moment
  currency : Key
  cash : Nat
  claims : List Book
  shifts : List Shift
  funds : List Series
  complete : Evidence
  noOther : Evidence

def books (f : File) := f.claims ++ f.shifts.map Shift.book
def debts (f : File) :=
  ((books f).map fun q => (q.obligation.deal,q.obligation.key)) ++
  f.funds.bind fun r =>
    let b := r.plan.opening.obligation
    [(b.deal,b.key),(b.deal,r.plan.keyReserve)]

def payments (f : File) := (books f).bind Book.settled
def journal (f : File) := payments f ++ f.funds.bind Series.acts
def capital (f : File) := f.funds.foldr (fun r n => Fund.target r.plan + n) 0
def cost (f : File) := given (books f) + capital f

def funded (f : File) (r : Series) :=
  r.plan.opening.entry == f.entry && r.plan.currency == f.currency &&
    match Fund.funded r.plan f.c f.s r.acts r.extra with
    | some z => z.ledger.reserved == Fund.target r.plan
    | none => false

def Covered (f : File) (r : Series) :=
  r.plan.opening.entry = f.entry ∧ r.plan.currency = f.currency ∧
    ∃ z : Fund.Sources, Fund.run r.plan f.c f.s r.acts = some z.ledger ∧
      Fund.Accounts z r.extra ∧ z.ledger.reserved = Fund.target r.plan

theorem funded_iff (f r) : funded f r = true ↔ Covered f r := by
  simp only [funded,Covered,Bool.and_eq_true,beq_iff_eq,← and_assoc]
  simp only [and_assoc,← Fund.financing]
  cases h : Fund.funded r.plan f.c f.s r.acts r.extra <;> simp [h]

def line (f : File) (q : Book) :=
  q.entry == f.entry && valid q && q.obligation.debtor == f.entry.entity &&
    q.obligation.conduct == .doAct && q.obligation.object == .money f.currency &&
    (atClose q).extra == 0

def Line (f : File) (q : Book) :=
  q.entry = f.entry ∧ Record q ∧ q.obligation.debtor = f.entry.entity ∧
    q.obligation.conduct = .doAct ∧ q.obligation.object = .money f.currency ∧
    (atClose q).extra = 0

def check (f : File) :=
  f.complete == .yes && f.entry.kind == .liquidation &&
  ordinary f.entry f.c f.s f.noOther == .ended &&
  Many.distinct (debts f) && Many.distinct ((journal f).map Item.uid) &&
  Many.distinct ((journal f).map Item.time) && (books f).all (line f) &&
  (f.shifts.all fun a => a.noReserve == .yes && legal a.book a.law) &&
  f.funds.all (funded f) && decide (cost f ≤ f.cash)

def Verified (f : File) :=
  f.complete = .yes ∧ f.entry.kind = .liquidation ∧ Closed f.entry f.c f.s ∧ f.noOther = .yes ∧
  Many.Distinct (debts f) ∧ Many.Distinct ((journal f).map Item.uid) ∧
  Many.Distinct ((journal f).map Item.time) ∧ (∀ q ∈ books f, Line f q) ∧
  (∀ a ∈ f.shifts, a.noReserve = .yes ∧ Legal a.book a.law) ∧
  (∀ r ∈ f.funds, Covered f r) ∧ cost f ≤ f.cash

theorem check_iff (f) : check f = true ↔ Verified f := by
  simp [check,Verified,normal,Many.distinct_iff,List.all_eq_true,line,Line,records,
    founded,funded_iff,and_assoc]



def close (f : File) : Option (Nat × Nat) :=
  if check f then some (Pool.restOf f.claims,f.cash-cost f) else none

theorem close_iff (f n m) : close f = some (n,m) ↔
    Verified f ∧ given f.claims + n = requested f.claims ∧ cost f + m = f.cash := by
  have h := Pool.balance f.claims
  unfold close
  rw [←check_iff]
  split
  · rename_i v
    have bound := ((check_iff _).mp v).2.2.2.2.2.2.2.2.2.2
    simp only [Option.some.injEq,Prod.mk.injEq,v,true_and]
    omega
  · rename_i v
    simp [v]

theorem each (f : File) (h : Verified f) (q) (hq : q ∈ f.claims) :
    Line f q ∧ writeOff q .debtor f.c f.s f.noOther = some (atClose q).openAmount ∧
    decideCase q f.c f.s (.noException .debtor f.noOther) =
      some (vacant (atClose q).openAmount) := by
  obtain ⟨_,_,c,u,_,_,_,all,_⟩ := h
  have l := all q (Joint.append.mpr (.inl hq))
  have e := l.1
  have r := l.2.1
  have d := l.2.2.1
  have w : writeOff q .debtor f.c f.s f.noOther = some (atClose q).openAmount := by
    simp [writeOff,records,r,e,Mortal.party,d,normal,c,u,rest]
  exact ⟨l,w,(ordinaryCase ..).mpr ⟨_,w,rfl⟩⟩

theorem successor (f : File) (h : Verified f) (a) (ha : a ∈ f.shifts) :
    a.noReserve = .yes ∧ Legal a.book a.law ∧
    decideCase a.book f.c f.s (.reassigned a.law) = some (assigned a.book a.law) ∧
    (assigned a.book a.law).ended = 0 ∧
    (atClose a.book).credited + continuing (assigned a.book a.law) = a.book.obligation.units := by
  obtain ⟨_,_,c,_,_,_,_,all,law,_⟩ := h
  obtain ⟨e,r,_⟩ := all a.book (Joint.append.mpr (.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)))
  obtain ⟨no,v⟩ := law a ha
  have ok := (statutory a.book f.c f.s a.law (assigned a.book a.law)).mpr
    ⟨r,by rw [e]; exact c,v,rfl⟩
  have z : (assigned a.book a.law).ended = 0 := by
    unfold assigned
    split <;> rfl
  have t := total _ _ _ _ _ ok
  rw [z,Nat.add_zero] at t
  exact ⟨no,v,ok,z,t⟩

theorem reserve (f : File) (h : Verified f) (r) (hr : r ∈ f.funds) :
    Legal r.plan.opening r.plan.law ∧
    Received (Fund.capital r.plan) f.c r.acts (Fund.target r.plan) ∧
    ∃ z : Fund.Sources, Fund.funded r.plan f.c f.s r.acts r.extra = some z ∧
      Received (Fund.service r.plan) f.c r.acts z.ledger.used ∧
      z.fromReserve + z.reserveLeft = Fund.target r.plan ∧
      z.ledger.used + z.ledger.outstanding + z.ledger.future = Fund.target r.plan := by
  obtain ⟨_,_,z,run,acc,paid⟩ := h.2.2.2.2.2.2.2.2.2.1 r hr
  obtain ⟨start,_,b,u,got,used,_,_,eq⟩ := (Fund.computed ..).mp run
  exact ⟨(Fund.source _ _ _ start).1,by rw [←paid,←eq]; exact got,
    z,(Fund.financing ..).mpr ⟨run,acc⟩,by rw [←eq]; exact used,
    acc.1.trans paid,(Fund.balances _ _ _ _ _ run).2.2⟩

theorem allPaid (qs : List Book) : Pool.restOf qs = 0 ↔
    ∀ q ∈ qs, (atClose q).credited = q.obligation.units := by
  induction qs with
  | nil => simp [Pool.restOf]
  | cons q qs ih =>
    change (atClose q).openAmount + Pool.restOf qs = 0 ↔ _
    have zero (x y : Nat) : x + y = 0 ↔ x = 0 ∧ y = 0 := by omega
    simp only [zero,Pool.cleared,ih,List.forall_mem_cons]

def Ready (f : File) :=
  Verified f ∧ ∀ q ∈ f.claims, Received q.obligation q.entry.when q.settled q.obligation.units

def ready (f : File) := check f && Pool.restOf f.claims == 0

theorem ready_iff (f) : ready f = true ↔ Ready f := by
  simp only [ready,Ready,Bool.and_eq_true,check_iff,beq_iff_eq,allPaid]
  apply and_congr_right
  intro v
  apply forall_congr'
  intro q
  apply forall_congr'
  intro hq
  have z := (each f v q hq).1.2.2.2.2.2
  have bal : (atClose q).credited + (atClose q).extra =
      volume q.obligation q.entry.when q.settled := ((settle_iff ..).mp rfl).2.1
  rw [z,Nat.add_zero] at bal
  rw [bal,received_iff]

theorem beforeIssue (f m) : close f = some (0,m) ↔ Ready f ∧ cost f + m = f.cash := by
  rw [←ready_iff,close_iff]
  have b := Pool.balance f.claims
  simp only [ready,Bool.and_eq_true,check_iff,beq_iff_eq,and_assoc]
  have z : given f.claims + 0 = requested f.claims ↔ Pool.restOf f.claims = 0 := by omega
  rw [z]


def ofEstate (e : Order.Estate) (c s : Moment) (absent : Evidence) : File :=
  ⟨e.entry,c,s,e.unit,e.property.cash,e.claims,[],[],e.complete,absent⟩

theorem exhausted_iff (e c s u n) :
    close (ofEstate e c s u) = some (n,0) ↔
    Pool.closedBook e c s u = some (n,e.claims.map fun q =>
      (q.obligation.deal,q.obligation.key,q.obligation.creditor,(atClose q).openAmount)) := by
  rw [close_iff,Pool.ledger]
  simp only [Verified,Pool.Exhausted,ofEstate,books,debts,journal,payments,
    cost,capital,Line,List.map_nil,List.append_nil,List.bind,List.foldr,
    Nat.add_zero,List.not_mem_nil,false_implies,implies_true,List.join,true_and,and_true,and_assoc]
  repeat' apply and_congr_right; intro
  all_goals omega

end Dogma.Windup.Disposal

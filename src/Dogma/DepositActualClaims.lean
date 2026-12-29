import Dogma.DepositActualBalance

set_option autoImplicit false
namespace Dogma.Deposit.Actual
open Price



def can (c : Case) (xs : Tape) (t : Moment) (k : Payee) :=
  if book c xs t = some (.lodged .held) then
    some (k == .buyer || endBy c.finish (part xs t) t)
  else none

theorem can_iff (c xs t k) : can c xs t k = some true ↔
    Facts c xs t ∧ payments (part xs t) = [] ∧
      (k = .buyer ∨ EndBy c.finish (part xs t) t) := by
  simp [can,Defects.if_result,lodged_iff,Outcome,endBy_iff,and_assoc]

theorem endAt (c xs t u) (h : Facts c xs t) (date : c.finish = some u) :
    endBy c.finish (part xs t) t = u.through t := by
  rw [Bool.eq_iff_iff,endBy_iff]
  constructor
  · rintro (⟨v,i,j⟩ | ⟨e,a,g⟩)
    · rw [date] at i
      cases i
      exact j
    · rw [(agreement _ _ _ h).1 e a g u date]
      exact ((part_iff ..).mp a).2
  · exact fun j => .inl ⟨u,date,j⟩

theorem atDate (c xs t u) (date : c.finish = some u) :
    can c xs t .seller = some true ↔
    Facts c xs t ∧ payments (part xs t) = [] ∧ u.through t = true := by
  simp [can,Defects.if_result,lodged_iff,Outcome,and_assoc]
  exact fun h _ => endAt _ _ _ _ h date

theorem unconfirmed (c xs t) : can c xs t .seller = some false ↔
    Facts c xs t ∧ payments (part xs t) = [] ∧ ¬ EndBy c.finish (part xs t) t := by
  have inv : endBy c.finish (part xs t) t = false ↔ ¬ EndBy c.finish (part xs t) t := by
    rw [← endBy_iff]
    cases endBy c.finish (part xs t) t <;> decide
  simp [can,Defects.if_result,lodged_iff,Outcome,and_assoc,inv]

theorem noDate (c xs t) (empty : c.finish = none) :
    can c xs t .seller = some true ↔
    Facts c xs t ∧ payments (part xs t) = [] ∧ Logged (part xs t) := by
  simp [can_iff,EndBy,empty,Logged]

theorem sameRight (r d xs t k) :
    can (.price r (some d)) xs t k = Ending.can r d xs t k := by
  have eq : Price.hear r (some d) xs t = some (.lodged .held) ↔
      book (.price r (some d)) xs t = some (.lodged .held) := by simp [legacy_iff]
  unfold can Ending.can
  simp only [eq]
  rfl

theorem closed (c xs t k) (h : book c xs t = some (.lodged (.out k))) (u)
    (le : t.through u = true) : ∀ j, can c xs u j = none := by
  have n : book c xs u ≠ some (.lodged .held) := by
    intro g
    cases finalPayee _ _ _ _ _ _ h le g
  intro j
  simp [can,n]


def recorded (c : Case) (xs : Tape) (t : Moment) (k : Payee) :=
  (book c xs t).map fun _ => applied (part xs t) k

theorem recorded_iff (c xs t k) : recorded c xs t k = some true ↔
    Facts c xs t ∧ (∃ z, Outcome c.finish (part xs t) z) ∧ Applied (part xs t) k := by
  simp [recorded,Option.map_eq_some,applied_iff]
  constructor
  · rintro ⟨⟨s,h⟩,a⟩
    have n : part xs t ≠ [] := by
      obtain ⟨e,m,_⟩ := a
      intro g
      rw [g] at m
      cases m
    obtain ⟨z,_,f,out⟩ := nonempty _ _ _ _ h n
    exact ⟨f,⟨z,out⟩,a⟩
  · rintro ⟨f,⟨z,out⟩,a⟩
    exact ⟨⟨.lodged z,(lodged_iff ..).mpr ⟨f,out⟩⟩,a⟩

theorem letter (c xs t) (h : recorded c xs t .buyer = some true) :
    ∃ a ∈ part xs t, ∃ b ∈ part xs t, b.time.earlier a.time = true ∧
      b.what.move = .sent ∧ a.what.move = .request b.uid ∧
      a.what.byParty = c.debt.debtor ∧ a.what.account = b.what.account := by
  obtain ⟨g,_,a,m,key,p⟩ := (recorded_iff ..).mp h
  obtain ⟨f,d,_,eq,_,_,_,ok⟩ := confirmation _ _ _ g
  obtain ⟨_,_,acc,_,_,who,req⟩ := ok a m
  simp [p,route] at who req
  obtain ⟨b,n,i,u,v⟩ := req
  exact ⟨a,m,b,n,i,v,by rw [u,p],by rw [← eq,who.1],acc.trans (ok b n).2.2.1.symm⟩

def recipient (c : Case) : Payee → Person
  | .buyer => c.debt.debtor
  | .seller => c.debt.creditor



theorem payment (c xs t k) (h : book c xs t = some (.lodged (.out k))) :
    ∃ e ∈ part xs t, payments (part xs t) = [e] ∧
      e.what.move = .paid k c.debt.object c.debt.units ∧ e.what.towards = recipient c k ∧
      (∃ d, c.entry = some d ∧ e.what.account = d.receipt.uid) ∧
      Applied (prior (part xs t) e) k := by
  obtain ⟨g,e,m,⟨o,n,p⟩,_,a⟩ := (lodged_iff ..).mp h
  obtain ⟨f,d,id,eq,_,_,_,ok⟩ := confirmation _ _ _ g
  have mem := (List.mem_filter.mp (show e ∈ payments (part xs t) by simp [m])).1
  obtain ⟨_,_,acc,_,_,who,units⟩ := ok e mem
  simp only [p] at units who
  refine ⟨e,mem,m,by rw [p,units.1,units.2,eq],?_,⟨d,id,acc⟩,a⟩
  cases k <;> simpa [route,Payee.who,recipient,eq] using congrArg Prod.snd who

theorem funds (c xs t) (h : Facts c xs t) :
    0 < c.debt.units ∧ c.debt.debtor ≠ c.debt.creditor ∧
      ∃ d, c.entry = some d ∧ directEnd c.debt d.receipt t true = false := by
  obtain ⟨f,d,i,eq,_,eff,_⟩ := confirmation _ _ _ h
  have b : Base f := eff.1.elim (fun z => z.1) (fun z => z.1)
  rw [← eq]
  exact ⟨b.2.2.1,b.1,d,i,by simp [directEnd,not_paid_directly f d t ((effect_iff ..).mpr eff)]⟩



theorem restoration (c xs t z) (h : book c xs t = some (.lodged z)) :
    (left c xs t = some c.debt.units ↔ z = .out .buyer) ∧
    (stock c xs t = some 0 ↔ ∃ k, z = .out k) := by
  have positive := (funds _ _ _ ((lodged_iff ..).mp h).1).1
  have nz := Nat.ne_of_gt positive
  cases z with
  | held => simp [left,stock,h,credited,Phase.restored,nz,Ne.symm nz]
  | out k => cases k <;> simp [left,stock,h,credited,Phase.restored,nz,Ne.symm nz]



def prospect (c : Case) (xs : Tape) (t : Moment) (r : Reading) (y : Yield) (k : Payee) :=
  if can c xs t k = some true ∧ c.entry.any (fun d => fits d .text .held y) = true then
    some (recipient c k,c.debt.object,c.debt.units,Directions.amount r k y.total)
  else none

theorem prospect_iff (c xs t r y k a o n q) :
    prospect c xs t r y k = some (a,o,n,q) ↔
    can c xs t k = some true ∧
    (∃ d, c.entry = some d ∧ y.account = d.receipt.uid) ∧
    y.paidBuyer = 0 ∧ y.paidSeller = 0 ∧ recipient c k = a ∧
    c.debt.object = o ∧ c.debt.units = n ∧
    ((k = .buyer ∨ r = .author) ∧ q = some y.total ∨ k = .seller ∧ r = .text ∧ q = none) := by
  have validGain : c.entry.any (fun d => fits d .text .held y) = true ↔
      (∃ d, c.entry = some d ∧ y.account = d.receipt.uid) ∧
      y.paidBuyer = 0 ∧ y.paidSeller = 0 := by
    cases c.entry <;> simp [Option.any,fits,follows,and_assoc]
    omega
  simp [prospect,Defects.if_result,validGain,Directions.amount_iff,and_assoc]

theorem competing (c xs t) :
    (can c xs t .buyer = some true ∧ can c xs t .seller = some true) ↔
    Facts c xs t ∧ payments (part xs t) = [] ∧ EndBy c.finish (part xs t) t := by
  simp only [can_iff]
  constructor
  · exact fun ⟨_,f,w,q⟩ => ⟨f,w,q.resolve_left (by decide)⟩
  · exact fun ⟨f,w,q⟩ => ⟨⟨f,w,.inl trivial⟩,f,w,.inr q⟩

def remaining (c : Case) (xs : Tape) (t : Moment) (r : Reading) (y : Yield) :=
  match book c xs t with
  | some (.lodged (.out k)) =>
    if c.entry.any (fun d => fits d r (.out k) y) && follows r (.out k) == Entitlement.given k then
      some (k,y.total - (y.paidBuyer + y.paidSeller))
    else none
  | _ => none

theorem remaining_iff (c xs t r y k n) :
    remaining c xs t r y = some (k,n) ↔
    book c xs t = some (.lodged (.out k)) ∧
    (∃ d, c.entry = some d ∧ fits d r (.out k) y = true) ∧
    (k = .buyer ∨ r = .author) ∧ y.paidBuyer + y.paidSeller + n = y.total := by
  have exactSum (d : Contribution) (h : fits d r (.out k) y = true) :
      y.total - (y.paidBuyer + y.paidSeller) = n ↔ y.paidBuyer + y.paidSeller + n = y.total := by
    have le := ((fits_iff ..).mp h).2.1
    omega
  unfold remaining
  cases book c xs t with
  | none => simp
  | some s =>
    cases s with
    | lodged z =>
      cases z with
      | held => simp
      | out j =>
        by_cases hj : j = k
        · subst j
          cases c.entry with
          | none => simp [Option.any]
          | some d =>
            cases h : fits d r (.out k) y
            · simp [Option.any,h]
            · simp [Option.any,h,follows_iff,exactSum d h]
        · simp [Defects.if_result,hj]
    | _ => simp



structure Sheet where
  state : State
  balance : Nat
  held : Nat
  sent : Bool
  request : Bool
  arrival : Bool
  buyer : Option Bool
  seller : Option Bool
  released : Option (Person × Object × Nat)
  deriving Repr, DecidableEq

def inspect (c : Case) (xs : Tape) (t : Moment) : Option Sheet :=
  let ys := part xs t
  (book c xs t).map fun s =>
    let live := s = .lodged .held
    let paid := match s with
      | .lodged (.out k) => some (recipient c k,c.debt.object,c.debt.units)
      | _ => none
    ⟨s,c.debt.units - credited c.debt s,if live then c.debt.units else 0,
      has ys .sent,applied ys .buyer,applied ys .seller,
      if live then some true else none,if live then some (endBy c.finish ys t) else none,paid⟩

theorem inspect_iff (c xs t a) : inspect c xs t = some a ↔
    Explains c xs t a.state ∧ left c xs t = some a.balance ∧ stock c xs t = some a.held ∧
    has (part xs t) .sent = a.sent ∧
    recorded c xs t .buyer = some a.request ∧ recorded c xs t .seller = some a.arrival ∧
    can c xs t .buyer = a.buyer ∧ can c xs t .seller = a.seller ∧
    a.released = (match a.state with
      | .lodged (.out k) => some (recipient c k,c.debt.object,c.debt.units)
      | _ => none) := by
  rw [← book_iff]
  cases a with
  | mk s n m sent req arr b w out =>
    cases h : book c xs t with
    | none => simp [inspect,h]
    | some z =>
      by_cases g : z = s
      · subst z
        simp [inspect,h,left,stock,can,recorded,and_assoc]
        intros
        exact and_congr_right' eq_comm
      · simp [inspect,h,g]



theorem omit_inspect (c xs t u) (h : Facts c xs t) (date : c.finish = some u) :
    inspect c (withoutClear xs) t = inspect c xs t := by
  have note : has (withoutClear (part xs t)) .sent = has (part xs t) .sent := by
    rw [Bool.eq_iff_iff,has_iff,has_iff]
    apply exists_congr
    intro a
    by_cases e : a.what.move = .clear <;> simp [omit_mem,e]
  have same (k : Payee) : applied (withoutClear (part xs t)) k = applied (part xs t) k := by
    rw [Bool.eq_iff_iff,applied_iff,applied_iff]
    apply exists_congr
    intro a
    by_cases e : a.what.move = .clear <;> cases k <;> simp [omit_mem,e]
  simp only [inspect,omit_book _ _ _ _ h date,endAt _ _ _ _ h date,
    endAt _ _ _ _ (omit_facts _ _ _ h) date]
  simp only [omit_part,note,same]

theorem snapshot (c xs ys t) (same : part xs t = part ys t) :
    inspect c xs t = inspect c ys t := by
  have eq : book c xs t = book c ys t := by
    cases c with
    | price r p =>
      simp only [book,Price.hear,Ending.audit,Ending.observed,Price.sameEnd,
        Price.dateRecorded,check,same]
    | paper f d v => simp only [book,paperOK,same]
  simp only [inspect,same,eq]

theorem noDoubleGain (c xs t r y k n) (ok : remaining c xs t r y = some (k,n)) :
    (y.paidBuyer = 0 ∨ y.paidSeller = 0) ∧ y.paidBuyer + y.paidSeller + n = y.total ∧
    (k = .seller → r = .author) ∧ stock c xs t = some 0 := by
  obtain ⟨p,⟨d,_,g⟩,w,u⟩ := (remaining_iff ..).mp ok
  exact ⟨(unique_gain _ _ _ _ g).1,u,by rintro rfl; exact w.resolve_left (by decide),
    (exhausted _ _ _ _ p).1⟩

end Dogma.Deposit.Actual

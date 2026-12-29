import Dogma.DepositExchangeRelease




set_option autoImplicit false
namespace Dogma.Deposit.ExchangePlan

inductive Action where
  | reserve
  | deliver
  deriving Repr, DecidableEq

structure Order where
  notary : Person
  creditor : Person
  account : Key
  asset : Object
  units : Nat
  action : Action
  deriving Repr, DecidableEq

variable (x : Plan) (t : Moment)

def Plan.order (a : Action) : Order :=
  ⟨x.file.office.who,x.file.debt.creditor,x.deposit.receipt.uid,
    x.file.debt.object,x.file.debt.units,a⟩



def duty : Option Order :=
  if mayAsk x t .seller then
    some (x.order (if Actual.applied (x.seen t) .seller then .deliver else .reserve))
  else none

def Arrived := ∃ a ∈ x.seen t, a.what.move = .arrives

theorem duty_iff (o : Order) :
    duty x t = some o ↔ Holding x t ∧ ¬Exited x t ∧ Met x.terms (x.seen t) ∧
    ((Arrived x t ∧ o = x.order .deliver) ∨ (¬Arrived x t ∧ o = x.order .reserve)) := by
  have a : Actual.applied (x.seen t) .seller = true ↔ Arrived x t :=
    Actual.applied_iff _ _
  rw [← a]
  have m : mayAsk x t .seller = true ↔ Holding x t ∧ ¬Exited x t ∧ Met x.terms (x.seen t) :=
    mayAsk_iff ..
  cases v : Actual.applied (x.seen t) .seller <;>
    simp [duty,v,m,and_assoc,eq_comm (a := o)]

theorem must_deliver (r : Rule) :
    duty x t = some (x.order .deliver) ↔ ready x t r .seller = true := by
  simp [duty_iff,ready_iff,Gate,Arrived,Actual.Applied,Plan.order,and_assoc]

theorem reserve_iff :
    duty x t = some (x.order .reserve) ↔
      Holding x t ∧ ¬Exited x t ∧ Met x.terms (x.seen t) ∧ ¬Arrived x t := by
  simp [duty_iff,Plan.order]



theorem reserved (o : Order) (h : duty x t = some o) :
    mayAsk x t .buyer = true ∧ ready x t .protect .buyer = false ∧
    observe x t = some .held ∧ o.units = x.file.debt.units ∧
    o.notary = x.file.office.who ∧ o.creditor = x.file.debt.creditor := by
  obtain ⟨held,_,met,a⟩ := (duty_iff ..).mp h
  have no : ready x t .protect .buyer = false := by
    rw [← Bool.not_eq_true,ready_iff]
    exact fun g => (g.2.1.resolve_left (by decide)) met
  refine ⟨(holder_iff ..).mpr held,no,(held_iff ..).mpr held,?_⟩
  rcases a with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact ⟨rfl,rfl,rfl⟩



def Received : Payee → Prop
  | .buyer => Met x.terms (x.seen t)
  | .seller => ∃ a ∈ x.seen t,
      a.what.move = .paid .seller x.file.debt.object x.file.debt.units

theorem obligation (held : Holding x t) (active : ¬Exited x t) :
    Received x t .buyer ↔ ∃ o, duty x t = some o := by
  have m : mayAsk x t .seller = true ↔ Received x t .buyer := by
    simp [mayAsk_iff,Gate,held,active,Received]
  rw [← m]
  cases g : mayAsk x t .seller <;> simp [duty,g]

theorem seller_received (k : Payee) (p : observe x t = some (.out k)) :
    Received x t .seller ↔ k = .seller := by
  obtain ⟨_,e,m,one,a,_⟩ := (observed_iff ..).mp p
  constructor
  · rintro ⟨b,i,j⟩
    have mem : b ∈ payments (x.seen t) := List.mem_filter.mpr ⟨i,by simp [j,withdrawal]⟩
    simp [one] at mem
    subst b
    rw [a] at j
    exact (Move.paid.inj j).1
  · rintro rfl; exact ⟨e,m,a⟩

theorem paid_after_receipt (r : Rule) (p : audit x t r = some (.out .seller)) :
    Received x t .buyer ∧ Received x t .seller := by
  obtain ⟨_,_,_,_,⟨e,m,_,a⟩,_⟩ := (seller_iff ..).mp p
  exact ⟨⟨e,m,a⟩,(seller_received x t _ ((filter_iff ..).mp p).1).mpr rfl⟩




def finish : Option Payee :=
  match audit x t .protect with
  | some (.out .seller) => some .seller
  | some (.out .buyer) => if permits x.file (x.seen t) then none else some .buyer
  | _ => none

theorem close_seller : finish x t = some .seller ↔ audit x t .recall = some (.out .seller) := by
  have eq : audit x t .recall = some (.out .seller) ↔ audit x t .protect = some (.out .seller) := by
    rw [seller_iff,seller_iff]
  rw [eq]
  unfold finish
  cases audit x t .protect with
  | none => simp
  | some p =>
    cases p with
    | held => simp
    | out k => cases k <;> simp <;> split <;> simp

theorem close_buyer : finish x t = some .buyer ↔
    audit x t .recall = some (.out .buyer) ∧ ¬Received x t .buyer := by
  have eq : finish x t = some .buyer ↔ audit x t .protect = some (.out .buyer) ∧
      permits x.file (x.seen t) = false := by
    unfold finish
    cases audit x t .protect with
    | none => simp
    | some p =>
      cases p with
      | held => simp
      | out k => cases k <;> simp
  rw [eq]
  constructor
  · rintro ⟨p,f⟩
    obtain ⟨h,e,a,_,q⟩ := (audit_iff ..).mp p
    refine ⟨(audit_iff ..).mpr ⟨h,e,a,.inl rfl,q⟩,?_⟩
    change ¬Met x.terms (x.seen t)
    rw [← condition x t h,f]
    decide
  · rintro ⟨p,no⟩
    obtain ⟨h,e,a,_,q⟩ := (audit_iff ..).mp p
    have earlier : ¬Met x.terms (prior (x.seen t) e) :=
      fun ⟨b,m,j⟩ => no ⟨b,(List.mem_filter.mp m).1,j⟩
    exact ⟨(audit_iff ..).mpr ⟨h,e,a,.inr earlier,q⟩,by
      rw [← Bool.not_eq_true,condition x t h]; exact no⟩




theorem finish_iff (k : Payee) :
    finish x t = some k ↔ audit x t .recall = some (.out k) ∧
      (Received x t .buyer ↔ Received x t .seller) := by
  cases k with
  | seller =>
    rw [close_seller]
    exact ⟨fun h => ⟨h,iff_of_true (paid_after_receipt x t .recall h).1 (paid_after_receipt x t .recall h).2⟩,
      And.left⟩
  | buyer =>
    rw [close_buyer]
    apply and_congr_right
    intro h
    rw [seller_received x t .buyer ((filter_iff ..).mp h).1]
    simp

theorem exchange_iff :
    finish x t = some .seller ↔
    (∃ k, finish x t = some k) ∧ Received x t .buyer ∧ Received x t .seller := by
  constructor
  · intro s
    exact ⟨⟨_,s⟩,paid_after_receipt x t .recall ((close_seller ..).mp s)⟩
  · rintro ⟨⟨k,s⟩,h,_⟩
    cases k with
    | buyer => exact False.elim (((close_buyer ..).mp s).2 h)
    | seller => exact s

theorem competition (r : Rule) :
    (ready x t r .buyer = true ∧ ready x t r .seller = true) ↔
      r = .recall ∧ Holding x t ∧ ¬Exited x t ∧ Met x.terms (x.seen t) ∧
      Actual.Applied (x.seen t) .buyer ∧ Arrived x t := by
  rw [ready_iff,ready_iff]
  constructor
  · rintro ⟨⟨h,a,b⟩,_,⟨v,m⟩,s⟩
    exact ⟨a.resolve_right (fun n => n m),h,v,m,b,s⟩
  · rintro ⟨rfl,h,v,m,b,s⟩
    exact ⟨⟨h,.inl rfl,b⟩,h,⟨v,m⟩,s⟩


theorem exit_persists (u : Moment) (le : t.through u = true) : Exited x t → Exited x u := by
  unfold Exited
  cases x.terms with
  | act => exact id
  | sale =>
    rintro ⟨e,a,b,c,d,i,v,z⟩
    refine ⟨e,a,b,c,d,i,?_,z⟩
    simp only [Moment.through_iff] at le v ⊢
    omega




theorem next_iff (u : Moment) (r : Rule) (k : Payee) (e : Step)
    (le : t.through u = true) (held : Holding x t) (facts : Facts x u)
    (p : Paid x u k e) (same : prior (x.seen u) e = x.seen t) :
    audit x u r = some (.out k) ↔
      ready x t r k = true ∧ (k = .buyer ∨ ¬Exited x u) := by
  have atStep : audit x u r = some (.out k) ↔
      Gate x u r (x.seen t) k ∧ Actual.Applied (x.seen t) k := by
    rw [audit_iff,← same]
    constructor
    · rintro ⟨_,b,q,g⟩
      have eq : e = b := by simpa using p.2.1.symm.trans q.2.1
      exact eq.symm ▸ g
    · exact fun h => ⟨facts,e,p,h⟩
  rw [atStep,ready_iff,and_iff_right held]
  cases k with
  | buyer => simp [Gate]
  | seller =>
    simp only [Gate]
    constructor
    · exact fun ⟨⟨a,m⟩,b⟩ => ⟨⟨⟨fun z => a (exit_persists x t u le z),m⟩,b⟩,.inr a⟩
    · exact fun ⟨⟨⟨_,m⟩,b⟩,a⟩ => ⟨⟨a.resolve_left (by decide),m⟩,b⟩



theorem follows_order (u : Moment) (o : Order) (k : Payee)
    (h : duty x t = some o) (le : t.through u = true)
    (w : audit x u .protect = some (.out k)) :
    k = .seller ∧ finish x u = some .seller ∧ Received x u .buyer ∧ Received x u .seller := by
  cases k with
  | seller =>
    have done := paid_after_receipt x u .protect w
    rw [seller_iff] at w
    exact ⟨rfl,(close_seller ..).mpr ((seller_iff ..).mpr w),done⟩
  | buyer =>
    obtain ⟨held,_,⟨a,m,g⟩,_⟩ := (duty_iff ..).mp h
    obtain ⟨_,e,p,absent,_⟩ := (audit_iff ..).mp w
    have future : ¬e.time.through t = true := by
      intro old
      have i : e ∈ x.seen t := (part_iff ..).mpr ⟨((part_iff ..).mp p.1).1,old⟩
      have used : e ∈ payments (x.seen t) :=
        List.mem_filter.mpr ⟨i,by simp [p.2.2.1,withdrawal]⟩
      rw [held.2] at used
      cases used
    obtain ⟨mem,earlier⟩ := (part_iff ..).mp m
    have time : a.time.through u = true ∧ a.time.earlier e.time = true := by
      simp only [Moment.through_iff,Moment.before_iff] at future le earlier ⊢
      omega
    have met : Met x.terms (prior (x.seen u) e) :=
      ⟨a,List.mem_filter.mpr ⟨(part_iff ..).mpr ⟨mem,time.1⟩,time.2⟩,g⟩
    exact False.elim ((absent.resolve_left (by decide)) met)


def dates := ((x.seen t).filter (fun e => e.what.move == x.terms.event)).map Item.time

theorem dates_iff (u : Moment) : u ∈ dates x t ↔
    ∃ e ∈ x.tape, e.time.through t = true ∧ e.what.move = x.terms.event ∧ e.time = u := by
  simp [dates,Plan.seen,List.mem_map,List.mem_filter,part_iff,and_assoc]

structure Sheet where
  phase : Phase
  counterDates : List Moment
  letters : List (Key × Moment × Bool)
  buyerMayAsk : Bool
  sellerMayAsk : Bool
  refundReady : Bool
  deliveryReady : Bool
  exchangeDuty : Option Order
  accepted : Bool
  mutualClose : Option Payee
  deriving Repr, DecidableEq




def evaluate (r : Rule) : Option Sheet :=
  (observe x t).map fun p =>
    ⟨p,dates x t,requests x t,mayAsk x t .buyer,mayAsk x t .seller,
     ready x t r .buyer,ready x t r .seller,duty x t,audit x t r == some p,finish x t⟩

theorem evaluate_iff (r : Rule) (a : Sheet) :
    evaluate x t r = some a ↔ observe x t = some a.phase ∧
    a.counterDates = dates x t ∧ a.letters = requests x t ∧
    a.buyerMayAsk = mayAsk x t .buyer ∧ a.sellerMayAsk = mayAsk x t .seller ∧
    a.refundReady = ready x t r .buyer ∧ a.deliveryReady = ready x t r .seller ∧
    a.exchangeDuty = duty x t ∧ (a.accepted = true ↔ audit x t r = some a.phase) ∧
    a.mutualClose = finish x t := by
  cases a
  simp only [evaluate,Option.map_eq_some',Sheet.mk.injEq]
  have flag (b : Bool) (p q : Option Phase) :
      (p == q) = b ↔ (b = true ↔ p = q) := by cases b <;> simp
  simp only [flag]
  constructor
  · rintro ⟨_,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,g,rfl⟩
    exact ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,g,rfl⟩
  · rintro ⟨h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,g,rfl⟩
    exact ⟨_,h,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,g,rfl⟩

theorem smaller_cut (xs : Tape) (u : Moment) (le : u.through t = true) :
    part (part xs t) u = part xs u := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    have l (q : e.time.through u = true) : e.time.through t = true := by
      simp only [Moment.through_iff] at le q ⊢
      omega
    unfold part at *
    cases a : e.time.through u
    · cases b : e.time.through t <;> simp [List.filter,a,b,ih]
    · simp [List.filter,a,l a,ih]

theorem same_exit (ys : Tape) (same : x.seen t = part ys t) (s : Sale) :
    left x.file x.tape t s = left x.file ys t s := by
  unfold left
  cases s.refusal with
  | none => rfl
  | some e =>
    cases u : e.time.through t with
    | false => simp [Option.any,Exchange.directed,u]
    | true =>
      have w : part x.tape e.time = part ys e.time := by
        rw [← smaller_cut t _ _ u,← smaller_cut t ys _ u]
        exact congrArg (fun a => part a e.time) same
      simp [Option.any,defaultRight,w]


theorem snapshot (r : Rule) (ys : Tape) (same : x.seen t = part ys t) :
    evaluate x t r = evaluate {x with tape := ys} t r := by
  have ended : x.ended t = Plan.ended {x with tape := ys} t := by
    simp only [Plan.ended]
    cases x.terms <;> simp [same_exit x t ys same]
  have validBoth : sound x t = sound {x with tape := ys} t := by
    unfold Plan.seen at same
    simp [sound,Plan.seen,concordant,Directions.Matter.distinctTime,currentKeys,same]
  have seen : x.seen t = Plan.seen {x with tape := ys} t := same
  have good (m : Rule) : admissible x t m = admissible {x with tape := ys} t m := by
    funext p
    cases p <;> simp only [admissible,gate,ended,seen] <;> try rfl
  simp only [evaluate,observe,dates,requests,mayAsk,ready,duty,audit,good,gate,
    finish,Plan.order,validBoth,ended,seen]

end Dogma.Deposit.ExchangePlan

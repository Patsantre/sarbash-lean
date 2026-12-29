import Dogma.CessionMailBridge
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Dogma.Cession.Mail
inductive Payee where
  | holder | previous | outsider
  deriving Repr, DecidableEq

def payee (s : State) (p : Person) :=
  if p=s.current.b.creditor then Payee.holder
  else if s.history.any fun x => x.old==p then Payee.previous else Payee.outsider

theorem previous_iff (s p) : payee s p=.previous ↔
    p≠s.current.b.creditor ∧ ∃ x ∈ s.history, x.old=p := by
  unfold payee
  by_cases h : p=s.current.b.creditor <;> simp [h,List.any_eq_true]

structure ReceiptLine where
  event : Item Delivery
  capacity : Payee
  actualHolder : Person
  notifiedPayee : Person
  missing : List Move
  credited : Nat
  unapplied : Nat
  balance : Nat
  deriving Repr, DecidableEq

def entry (b : Box) (s : State) (x : Item Delivery) : ReceiptLine :=
  let n := discharge b s x
  ⟨x,payee s x.what.recipient,s.current.b.creditor,target b x.time s.first s.history,
    gaps b x.time s.history,n,x.what.units-n,s.current.b.units-n⟩

theorem receiptLine_iff (b s x z) : entry b s x=z ↔
    z.event=x ∧ z.capacity=payee s x.what.recipient ∧
    z.actualHolder=s.current.b.creditor ∧ z.notifiedPayee=target b x.time s.first s.history ∧
    z.missing=gaps b x.time s.history ∧
    z.credited=(if participant s x && (x.what.recipient==z.actualHolder ||
      x.what.recipient==z.notifiedPayee) then min s.current.b.units x.what.units else 0) ∧
    z.credited+z.unapplied=x.what.units ∧ z.credited+z.balance=s.current.b.units := by
  have a : discharge b s x≤x.what.units ∧ discharge b s x≤s.current.b.units := by
    unfold discharge;split <;> omega
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp only [entry];omega,by simp only [entry];omega⟩
  obtain ⟨d,c,u,v,t,n,e,f⟩ := z
  simp only
  rintro ⟨w,rfl,rfl,rfl,rfl,h,j,l⟩
  subst d
  change _=discharge b s x at h
  simp [entry];omega

theorem permitsDelay (b s x m) :
    m ∈ (entry b s x).missing ↔
      ∃ y, Final b x.time s.history y ∧ m ∈ s.history ∧
        m.date.through y.date=true ∧ clear b x.time m=false := gaps_iff ..

def recordEntry (b : Box) (s : State) (x : Item Action) (rest : List ReceiptLine) :=
  match x.what with
  | .pass .. => rest
  | .pay p => entry b s ⟨x.uid,x.deal,x.time,p⟩ :: rest

def movements : List (Item Action) → List (Item Delivery)
  | [] => []
  | x::xs => match x.what with
    | .pass .. => movements xs
    | .pay p => ⟨x.uid,x.deal,x.time,p⟩ :: movements xs

def detail (b : Box) (s : State) : List (Item Action) → Option (State × List ReceiptLine)
  | [] => some (s,[])
  | x::xs => do
    let a ← next b s x
    let (z,rest) ← detail b a xs
    return (z,recordEntry b s x rest)

theorem detail_state (b s xs) : (detail b s xs).map Prod.fst=run b s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : next b s x with
    | none => simp [detail,run,h]
    | some a =>
      simp only [run,h,Option.some_bind,←ih]
      cases g : detail b a xs <;> simp [detail,h,g]

theorem everyPayment (b s xs z rows) (h : detail b s xs=some (z,rows)) :
    rows.map ReceiptLine.event=movements xs := by
  induction xs generalizing s rows with
  | nil => simp [detail] at h; simp [h.2.symm,movements]
  | cons x xs ih =>
    simp only [detail,bind,Option.bind_eq_some] at h
    obtain ⟨a,_,⟨q,r⟩,m,e⟩ := h
    cases e
    cases k : x.what <;> simp [recordEntry,k,movements,ih _ _ m,entry]



def receipts (r : Right) (b : Box) (t : Moment) (xs : List (Item Action)) :=
  let es := xs.filter (fun x => x.time.through t)
  (movements es, if Trace.ordered es then detail b (beginAt r) es else none)

theorem projection (r b t xs) : (receipts r b t xs).2.map Prod.fst=review r b t xs := by
  simp only [receipts,review]
  split
  · exact detail_state ..
  rfl

theorem includesAll (r b t xs z rows) (h : (receipts r b t xs).2=some (z,rows)) :
    rows.map ReceiptLine.event=(receipts r b t xs).1 ∧
    z.current.b.units+z.toHolder+z.toOthers=r.b.units ∧
    z.toHolder+z.toOthers+z.ineffective=cash (xs.filter fun x => x.time.through t) ∧
    z.toHolder+z.toOthers≤r.b.units := by
  refine ⟨?_,no_duplicate _ _ _ _ _ (by rw [←projection,h];rfl)⟩
  simp only [receipts] at h ⊢
  split at h
  · exact everyPayment _ _ _ _ _ h
  contradiction

end Dogma.Cession.Mail

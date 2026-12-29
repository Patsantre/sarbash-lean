import Dogma.Windup
set_option autoImplicit false
namespace Dogma.Windup



structure Property where
  cash : Nat
  transfer : Item Delivery
  shareholders : List Person
  deriving Repr, DecidableEq

def asset (q : Book) (p : Property) (unit : Key) :=
  let x := p.transfer
  let b := q.obligation
  let v := atClose q
  valid q && q.entry.entity==b.debtor && b.object== .money unit &&
  v.extra==0 && v.openAmount==0 && Trace.ordered (q.settled++[x]) &&
  x.time.earlier q.entry.when && x.deal==b.deal && x.what.giver==b.debtor &&
  x.what.recipient != b.debtor && decide (x.what.recipient ∈ p.shareholders) &&
  x.what.forKey != b.key && x.what.object==b.object && decide (0<x.what.units) &&
  v.credited+x.what.units==p.cash && status q.entry q.entry.when q.entry.known== .ended &&
  q.entry.kind== .liquidation && b.conduct== .doAct

def Distributed (q : Book) (p : Property) (unit : Key) :=
  let x := p.transfer
  let b := q.obligation
  let v := atClose q
  Record q ∧ q.entry.entity=b.debtor ∧ b.object=.money unit ∧
  v.extra=0 ∧ v.openAmount=0 ∧ Trace.Admissible (q.settled++[x]) ∧
  x.time.earlier q.entry.when=true ∧ x.deal=b.deal ∧ x.what.giver=b.debtor ∧
  x.what.recipient≠b.debtor ∧ x.what.recipient ∈ p.shareholders ∧
  x.what.forKey≠b.key ∧ x.what.object=b.object ∧ 0<x.what.units ∧
  v.credited+x.what.units=p.cash ∧ Closed q.entry q.entry.when q.entry.known ∧
  q.entry.kind=.liquidation ∧ b.conduct=.doAct

theorem distributed (q p u) : asset q p u=true ↔ Distributed q p u := by
  simp [asset,Distributed,records,completed,Trace.ordered_iff,and_assoc]

theorem preceding (xs : List (Item Delivery)) (e x : Item Delivery)
    (h : Trace.Admissible (xs++[e])) (g : x ∈ xs) : x.time.earlier e.time=true ∧ x.uid≠e.uid := by
  induction xs with
  | nil => cases g
  | cons y ys ih =>
    cases h with
    | cons _ _ k p =>
      rcases List.mem_cons.mp g with rfl|g
      · have a := p e (Joint.append.mpr (.inr (by simp)))
        exact ⟨(Moment.before_iff ..).mpr a.2,a.1⟩
      · exact ih k g

theorem surplus (q p u) (h : asset q p u=true) :
    (∀ x ∈ q.settled,x.time.earlier p.transfer.time=true ∧ x.uid≠p.transfer.uid) ∧
    q.obligation.units+p.transfer.what.units=p.cash ∧
    writeOff q .debtor q.entry.when q.entry.known .yes=some 0 := by
  have a := (distributed ..).mp h
  have g : (atClose q).credited+(atClose q).openAmount=q.obligation.units :=
    (settle_iff _ _ _ |>.mp rfl).1
  obtain ⟨r,m,_,_,z,d,_,_,_,_,_,_,_,_,w,endOk,_⟩ := a
  rw [z,Nat.add_zero] at g
  refine ⟨fun x h => preceding _ _ _ d h,g ▸ w,?_⟩
  simp [writeOff,records,r,m,Mortal.party,normal,endOk,rest,z]



def right (q : Book) (r : Cession.Right) := {r with b:=rest q}
def contractual : Cession.Basis → Bool
  | .agreement _ => true
  | _ => false

def assign (q : Book) (r : Cession.Right) (e : Cession.Event) (c s : Moment) (ok : Bool) :=
  if valid q && q.obligation==r.b && q.entry.entity==r.b.creditor &&
     status q.entry c s== .ended && e.move.date.earlier q.entry.when &&
     contractual e.cause && q.settled.all (fun x => x.time.earlier e.move.date)
  then Cession.change (right q r) e s ok else none

theorem advanced (q r e c s ok share) :
    assign q r e c s ok=some share ↔
    Record q ∧ q.obligation=r.b ∧ q.entry.entity=r.b.creditor ∧
    Closed q.entry c s ∧ e.move.date.earlier q.entry.when=true ∧
    contractual e.cause=true ∧ (∀ x ∈ q.settled,x.time.earlier e.move.date=true) ∧
    Cession.Change (right q r) e s ok share := by
  unfold assign
  split <;> simp_all [records,completed,List.all_eq_true,Cession.change_iff,and_assoc]
  rename_i no
  intro a b d k j y g _
  obtain ⟨x,u,v⟩ := no a b d k j y
  simp [g x u] at v

theorem survivor (q r e c s ok share) (h : assign q r e c s ok=some share) :
    (atClose q).credited+share.acquired.b.units+share.prior.b.units=q.obligation.units ∧
    share.acquired.b.debtor=q.obligation.debtor ∧
    share.acquired.b.creditor=e.move.next ∧ share.acquired.b.creditor≠q.entry.entity := by
  obtain ⟨_,g,w,_,_,_,_,z⟩ := (advanced ..).mp h
  have i := Cession.immutable _ _ _ _ _ ((Cession.change_iff ..).mpr z)
  have m : (atClose q).credited+(atClose q).openAmount=q.obligation.units :=
    (settle_iff _ _ _ |>.mp rfl).1
  have a : share.acquired.b.creditor=e.move.next := by
    have t := z.2.2.2.2.2.2.2.2.2.1
    rw [t]
  rw [Nat.add_assoc,i.1]
  refine ⟨m,i.2.1,a,?_⟩
  have v := z.2.2.1
  have o : q.obligation.creditor=e.move.old := v.2.2.2.1
  rw [a,w,←g,o]
  exact Ne.symm v.2.2.2.2.1
end Dogma.Windup

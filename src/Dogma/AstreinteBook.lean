import Dogma.AstreinteAct
import Dogma.ForfeitFile
set_option autoImplicit false
namespace Dogma.Redress.Nature.Choice.Act

theorem late (r t) : 0<due r t ↔
    0<r.award ∧ finalAt r t=true ∧
    ((r.x.case.scale=.single ∧ (start r).earlier (endTime r t)=true) ∨
     (r.x.case.scale=.perDay ∧ r.x.case.start<(endTime r t).day)) := by
  have pos (a b : Nat) : 0<a*b ↔ 0<a ∧ 0<b := by
    constructor
    · intro h
      cases a <;> cases b <;> simp_all
    · exact fun ⟨h,k⟩ => Nat.mul_pos h k
  rw [due,pos]
  cases e : finalAt r t <;> cases a : r.x.case.scale <;> cases h : (start r).earlier (endTime r t) <;>
    simp [periods,e,a,h] <;> omega

theorem stop (r : Record) (t : Moment) (y : Receipt)
    (u : r.delivered=some y) (w : y.e.time.through t=true)
    (s : finalAt r y.e.time=true) :
    due r t=due r y.e.time ∧ openAt r t=false := by
  have h : finalAt r t=true := by
    obtain ⟨d,f,g⟩ := (finality ..).mp s
    refine (finality ..).mpr ⟨d,f,?_⟩
    simp only [Moment.through_iff] at *
    omega
  have j : y.e.time.through y.e.time=true := by simp [Moment.through]
  simp [due,periods,h,s,endTime,u,j,w,openAt,receiptAt,Option.filter]



def duty (r : Record) (u : Moment) :=
  let f := r.x.case
  let b := f.suit.obligation
  Bond.mk f.number b.deal b.key (.derived f.number) b.debtor b.creditor .doAct
    (.money f.unit) (due r u)

theorem civil (p c r t) (h : Proper p c r t) (n : 0<due r t) :
    let f := r.x.case
    (duty r t).creditor=f.suit.obligation.creditor ∧
    (duty r t).debtor=f.suit.obligation.debtor ∧
    (duty r t).key≠f.suit.obligation.key ∧
    (duty r t).object=.money f.unit ∧ Applies f ∧
    (duty r t).units=due r t ∧ Values r.x r.award := by
  have g := ((late ..).mp n).1
  obtain ⟨j,k⟩ := h.1
  rcases k with a | ⟨_,u,v,_⟩
  · omega
  · exact ⟨rfl,rfl,Ne.symm j.2.1,rfl,u,rfl,v⟩




theorem attribution (r t) (title : Forfeit.Title)
    (h : title.obligation=r.x.case.suit.obligation)
    (o : title.countervalue=.money r.x.case.unit) (e : Item Delivery) :
    Qualifies (duty r t) e ↔
    Qualifies (Forfeit.debt title r.x.case.number (due r t)) e := by
  simp [Qualifies,Owes,duty,Forfeit.debt,h,o]

abbrev Cash := List (Item Delivery)

def sound (r : Record) (t : Moment) (xs : Cash) :=
  Trace.ordered xs && xs.all (fun e =>
    !e.time.through t || (e.uid != r.x.case.number &&
      r.delivered.all (fun y => !y.e.time.through t || (y.e.uid != e.uid && y.e.time != e.time)) &&
      (!(duty r t).direct e || decide (volume (duty r t) e.time xs≤due r e.time)))) &&
    decide (volume (duty r t) t xs≤due r t)

def statement (p c r t xs) :=
  if usable p c r t=true ∧ sound r t xs=true then some (Dogma.balance (duty r t) t xs) else none

theorem account (p c r t xs z) : statement p c r t xs=some z ↔
    Proper p c r t ∧ sound r t xs=true ∧
      ∃ n,Received (duty r t) t xs n ∧ Balances (due r t) n z := by
  simp only [statement,Bool.and_eq_true,coherent]
  split
  · next h =>
    rw [Option.some.injEq,balance_iff]
    exact ⟨fun k => ⟨(coherent ..).mp h.1,h.2,k⟩,fun k => k.2.2⟩
  · next h => exact ⟨fun z => by contradiction,fun k => (h ⟨(coherent ..).mpr k.1,k.2.1⟩).elim⟩

theorem timely {p c r t xs z} (h : statement p c r t xs=some z) (e : Item Delivery)
    (a : e∈xs) (b : e.time.through t=true) (d : Qualifies (duty r t) e) :
    volume (duty r t) e.time xs≤due r e.time ∧
    z.credited=volume (duty r t) t xs ∧ z.openAmount+z.credited=due r t ∧ z.extra=0 := by
  obtain ⟨_,u,n,k,w⟩ := (account ..).mp h
  simp only [sound,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at u
  have f := u.1.2 e a
  simp only [b,(direct_iff ..).mpr d,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at f
  have v := (received_iff ..).mpr k
  unfold Balances at w
  exact ⟨f.2,by omega⟩

end Dogma.Redress.Nature.Choice.Act

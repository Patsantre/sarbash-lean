import Dogma.PromiseSuit
import Dogma.PaymentTitle




set_option autoImplicit false
namespace Dogma.Personal.Transfer.Single
open Promise Routes.Tape

def post (e : Item Delivery) : Item Action := ⟨e.uid,e.deal,e.time,.onBail e.what⟩
def record (x : DebtBalance) (e : Item Delivery) (n : Nat) : Cession.Receipt :=
  ⟨e.what.forKey,{e with what:={e.what with forKey:=x.principal.key}},n⟩

def original (j : Cession.Receipt) : Item Delivery :=
  {j.delivery with what:={j.delivery.what with forKey:=j.basis}}

theorem faithful (x e n) :
    original (record x e n)=e ∧ (record x e n).basis=e.what.forKey ∧
    (record x e n).delivery.what.forKey=x.principal.key := ⟨rfl,rfl,rfl⟩

def fund (c : Cover) (x : DebtBalance) (d : Replacement.Attributes)
    (e : Item Delivery) (w : Balance) : Fund :=
  let b := x.principal
  ⟨c.guaranty,true,⟨{b with units:=x.due},.ordinary,d⟩,
    ⟨c.guaranty.id,b.deal,b.key,b.debtor,b.creditor,c.guaranty.surety,e.time⟩,
    record x e (x.due-w.debt.face),c.spent,b⟩

def ordered (x : DebtBalance) (d : Replacement.Attributes) (e : Item Delivery) (t : Moment) :=
  e.time.through t && x.file.defaultAt.any (fun u => d.due.through u)

def process (c : Cover) (x : DebtBalance) (d : Replacement.Attributes)
    (a t : Moment) (e : Item Delivery) : Option (Balance × Result) := do
  if ordered x d e t then
    let w ← go c x a t [post e]
    let z ← result (fund c x d e w) t
    some (w,z)
  else none

theorem trace (c x d a t e w z) : process c x d a t e=some (w,z) ↔
    ordered x d e t=true ∧ go c x a t [post e]=some w ∧
    permitted (fund c x d e w) ∧
    (Cession.change (fund c x d e w).primary (entry (fund c x d e w)) t true).map
      Comparison.effect=some z := by
  rw [←together]
  cases k : ordered x d e t <;> simp [process,k,Option.bind_eq_some,and_assoc]

theorem credited (c x d a t e w z) (h : process c x d a t e=some (w,z)) :
    e.what.forKey=c.guaranty.id ∧ e.what.forKey≠x.principal.key ∧
    e.what.giver=c.guaranty.surety ∧ e.what.recipient=x.principal.creditor ∧
    w.excessD=0 ∧ z.successor.units+w.excessP=e.what.units ∧
    z.held=w.debt.face ∧ z.held+z.successor.units=x.due ∧
    w.debt.free+z.successor.units=amount (prepare c x a) x.due := by
  obtain ⟨u,v,y⟩ := (trace ..).mp h
  have ok := (together ..).mpr y
  obtain ⟨_,_,_,_,_,_,size,sum,_⟩ := extent _ _ _ ok
  change z.successor.units=x.due-w.debt.face at size
  change z.held+z.successor.units=x.due at sum
  have hist := Routes.Tape.once _ _ _ _ _ _ v
  have time := ((Bool.and_eq_true _ _).mp u).1
  simp only [posted,window,List.filter,post,time,if_true,List.map,
    Routes.Tape.entry,incoming,under,Nat.add_zero] at hist
  obtain ⟨r,rc,_,_,dif,_,_,entries,walk⟩ := (Routes.Tape.permitted ..).mp v
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp rc
  have snap : window t [post e]=[post e] := by simp [window,post,time]
  rw [snap] at entries
  have bind := entries _ (List.mem_cons_self _ _)
  simp only [valid,addressed,post,Bool.and_eq_true,Bond.direct,beq_iff_eq] at bind
  have paid : e.what.forKey=c.guaranty.id := bind.2.1.1.1.1.2
  have giver : e.what.giver=c.guaranty.surety := bind.2.1.1.1.2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,⟨_,_,_,_,_,addr,_⟩,_⟩ := ((title ..).mp ok).1
  rw [posted,snap] at walk
  have path := (course ..).mpr walk
  simp only [List.map,post,Routes.Tape.entry,applyAll,add,Option.bind,Option.some.injEq,start] at path
  have zero : w.excessD=0 := by rw [←path]
  exact ⟨paid,by rw [paid];exact dif,giver,addr,by omega⟩

theorem proceeds (c x d a t e w z) (h : process c x d a t e=some (w,z)) :
    z.successor.units=min (amount (prepare c x a) x.due) e.what.units := by
  obtain ⟨u,v,_⟩ := (trace ..).mp h
  have time := ((Bool.and_eq_true _ _).mp u).1
  obtain ⟨r,rc,_,_,_,_,_,_,walk⟩ := (Routes.Tape.permitted ..).mp v
  obtain ⟨_,_,rfl⟩ := (recover_iff ..).mp rc
  have snap : window t [post e]=[post e] := by simp [window,post,time]
  rw [posted,snap] at walk
  have path := (course ..).mpr walk
  simp only [List.map,post,Routes.Tape.entry,applyAll,add,Option.bind,Option.some.injEq,start] at path
  obtain ⟨_,_,_,_,_,_,remain,sum,_⟩ := credited _ _ _ _ _ _ _ _ h
  rw [←path] at remain
  simp only at remain
  have small : amount (prepare c x a) x.due ≤ x.due := Nat.min_le_left ..
  omega

theorem identity (c x d a t e w z) (h : process c x d a t e=some (w,z)) :
    z.successor={x.principal with creditor:=c.guaranty.surety,units:=z.successor.units} ∧
    z.terms=d ∧ z.date=e.time ∧ original (fund c x d e w).paid=e := by
  obtain ⟨_,_,y⟩ := (trace ..).mp h
  have ok := (together ..).mpr y
  obtain ⟨_,b⟩ := fixedInstrument _ _ _ ok
  obtain ⟨_,_,_,_,u,v,f,_⟩ := extent _ _ _ ok
  refine ⟨?_,u,v,rfl⟩
  rw [f]
  exact b
end Dogma.Personal.Transfer.Single

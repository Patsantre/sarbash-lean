import Dogma.ChattelHandover




set_option autoImplicit false
namespace Dogma.Redress.Chattel.Office.Close
open Replacement.Action (Supply Completion)

def credit (x : Claim) (h : Item Change) : Item Delivery :=
  ⟨h.uid,h.deal,h.time,⟨x.debt.key,x.debt.debtor,x.debt.creditor,.thing x.thing,1⟩⟩

def insert (act : Item Delivery) : List (Item Delivery) → List (Item Delivery)
  | [] => [act]
  | e::es => if act.time.earlier e.time then act::e::es else e::insert act es

def finalCase (c : Roll.Case) (h : Item Change) (t : Moment) : Roll.Case :=
  let s := {c.request.suit with completed:=some h.time}
  {c with f:={c.f with cut:=t},request:={c.request with suit:=s},tape:=insert (credit c.right h) c.tape}

def free (c : Roll.Case) (w : Writ) (p h : Item Change) (t : Moment) :=
  c.request.suit.completed.isNone &&
  (c.tape.filter (fun e => e.time.through t)).all fun e =>
    e.uid != w.uid && e.uid != p.uid && e.uid != h.uid &&
    e.time != p.time && e.time != h.time && (newDuty c.incident c.loss).direct e

def done (c : Roll.Case) (s : Supply) (d : Option (Item Completion))
    (w : Writ) (p h : Item Change) (t : Moment) :=
  c.control==.direct && free c w p h t && h.time.through t &&
  enforce .property s c.f c.claims c.right c.request c.priority c.place d w [p,h] t==
    some .received

def resolve (c : Roll.Case) (s : Supply) (d : Option (Item Completion))
    (w : Writ) (p h : Item Change) (t : Moment) :=
  if done c s d w p h t then
    match Roll.resolve c .delivery, Roll.resolve (finalCase c h t) .delivery with
    | some (some k,m),some (none,n) => if k=w.ground then some (m,n) else none
    | _,_ => none
  else none

theorem answers (c s d w p h t m n) :
    resolve c s d w p h t=some (m,n) ↔
      done c s d w p h t=true ∧
      Roll.resolve c .delivery=some (some w.ground,m) ∧
      Roll.resolve (finalCase c h t) .delivery=some (none,n) := by
  cases j : Roll.resolve c .delivery with
  | none => simp [resolve,j]
  | some z =>
    obtain ⟨k,y⟩ := z
    cases l : Roll.resolve (finalCase c h t) .delivery with
    | none => cases k <;> simp [resolve,j,l]
    | some z =>
      obtain ⟨g,b⟩ := z
      cases k <;> cases g <;> simp [resolve,j,l,and_assoc]
      split <;> rename_i g <;> simp [g]

theorem passed (c s d w p h t m n)
    (a : resolve c s d w p h t=some (m,n)) :
    p.time.through t=true ∧ h.time.through t=true ∧
    Official w c.request.suit p w.obligation.debtor w.official ∧
    Official w c.request.suit h w.official w.obligation.creditor ∧
    Roll.given c=0 ∧ Roll.given (finalCase c h t)=1 ∧
    (c.harm=.value → m=none ∧ n=none) := by
  obtain ⟨e,i,j⟩ := (answers ..).mp a
  simp only [done,Bool.and_eq_true,beq_iff_eq,and_assoc] at e
  obtain ⟨_,_,u,q⟩ := e
  obtain ⟨_,_,_,g⟩ := (complete ..).mp q
  have r := (Roll.entered _ _ _ _ i).2.1
  have y := Roll.delivered _ _ _ _ j h.time rfl u
  have both : p.time.through t=true := by
    cases k : p.time.through t with
    | true => rfl
    | false => simp [Completed,known,List.filter_cons,k,u] at g
  simp only [known,List.filter_cons,both,u,if_true,List.filter_nil] at g
  obtain ⟨p',h',l,_,_,m',n'⟩ := g
  cases l
  refine ⟨both,u,m',n',r,y.1,?_⟩
  intro v
  refine ⟨?_,y.2.2.2 v⟩
  cases m with
  | none => rfl
  | some o => exact Option.noConfusion (Roll.valueOnly _ _ _ _ v i).1

theorem distinct (c s d w p h t m n)
    (a : resolve c s d w p h t=some (m,some n)) :
    c.harm=.independent ∧ c.liable=true ∧
      Balances c.loss.units (Roll.paid (finalCase c h t)) n := by
  obtain ⟨l,y,z⟩ := Roll.account _ _ _ _ ((answers ..).mp a).2.2
  exact ⟨l.resolve_right (by simp),y,z⟩

end Dogma.Redress.Chattel.Office.Close

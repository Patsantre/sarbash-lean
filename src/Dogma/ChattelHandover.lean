import Dogma.ChattelOffice


set_option autoImplicit false
namespace Dogma.Redress.Chattel.Office
open Replacement.Action (Supply Completion)

def process (k : Option Why) (f : File) (x : Claim) (r : Request) (w : Writ)
    (xs : Log) (t : Moment) :=
  if f.cut.through t && concerns w f x w.ground && k==some w.ground
  then progress w r.suit (known xs t) else none

theorem review (k f x r w xs t a) : process k f x r w xs t=some a ↔
    f.cut.through t=true ∧ Award w f x w.ground ∧ k=some w.ground ∧
    progress w r.suit (known xs t)=some a := by
  rw [process,Defects.if_result]
  simp [authority,and_assoc]

def enforce (m : Replacement.Action.Mode) (s : Supply) (f : File) (cs : List Claim) (x : Claim)
    (r : Request) (k : ProofState) (h : Holding) (e : Option (Item Completion))
    (w : Writ) (xs : Log) (t : Moment) :=
  process (Replacement.Action.get m s f cs x r k h e) f x r w xs t

theorem complete (m s f cs x r k h e w xs t) :
    enforce m s f cs x r k h e w xs t=some .received ↔
    f.cut.through t=true ∧ Award w f x w.ground ∧
    Replacement.Action.get m s f cs x r k h e=some w.ground ∧ Completed w r.suit (known xs t) := by
  rw [enforce,review,receipt]

theorem term (m s f cs x r k h e w xs t)
    (p : enforce m s f cs x r k h e w xs t=some .received) :
    h=.debtor ∧ r.safeguarded=true ∧ w.terms=r.terms ∧
    ∃ a b,known xs t=[a,b] ∧ a.uid≠b.uid ∧ a.time.earlier b.time=true ∧
      a.what=.move ⟨w.uid,x.debt.key,x.thing,w.official,x.debt.debtor,w.official,
        x.terms,x.title,true,false⟩ ∧
      b.what=.move ⟨w.uid,x.debt.key,x.thing,w.official,w.official,x.debt.creditor,
        x.terms,x.title,true,false⟩ := by
  obtain ⟨_,⟨_,_,_,_,_,u,v,g,z,_⟩,l,a,b,d,i,j,aa,bb⟩ := (complete ..).mp p
  obtain ⟨_,h',safe,_⟩ := Replacement.Action.existsNow _ _ _ _ _ _ _ _ _ _ l
  obtain ⟨_,_,_,_,base⟩ := (Replacement.Action.conditions ..).mp l
  obtain ⟨_,_,_,_,_,_,_,cond,_⟩ := (order_iff .direct k f cs x h r w.ground).mp base
  obtain ⟨_,_,_,_,_,aa⟩ := aa
  obtain ⟨_,_,_,_,_,bb⟩ := bb
  exact ⟨h',safe,g.trans cond.symm,a,b,d,i,j,by simpa [u,v,g,z] using aa,
    by simpa [u,v,g,z] using bb⟩

theorem single (m s f cs x r k h e w xs t m' s' x' r' e' w' ys u)
    (a : enforce m s f cs x r k h e w xs t=some .received)
    (b : enforce m' s' f cs x' r' k h e' w' ys u=some .received) :
    x=x' ∧ w.ground=w'.ground ∧ r.terms=r'.terms := by
  have p := (Replacement.Action.conditions ..).mp ((complete ..).mp a).2.2.1
  have q := (Replacement.Action.conditions ..).mp ((complete ..).mp b).2.2.1
  exact sameTerms _ _ _ _ _ _ _ _ _ _ _
    p.2.2.2.2 q.2.2.2.2

end Dogma.Redress.Chattel.Office

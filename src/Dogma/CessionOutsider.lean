import Dogma.ActiveBalance
import Dogma.CessionApprovalTrials
set_option autoImplicit false
namespace Dogma.Cession.Votes.Outsider
open Plural.Active




def file (r : Right) (s : Parties.Side) : FileAt :=
  let g : Parties.Group := ⟨⟨r.b.debtor,[]⟩,s,.another⟩
  let f : Plural.File := ⟨g,r.b.key,r.b.deal,r.b.source,r.b.basis,r.b.object,r.b.units⟩
  ⟨⟨f,{agreed:=true},{},none⟩,r.terms.due,[],none⟩

def supported (r : Right) (m : Move) (c : Bargain) (sig : List Approval) (g : Group) :=
  allowed r m m.date c {approvals:=sig,group:=g} Trials.plain

theorem partners {r m c sig xs} (h : supported r m c sig (.partnership xs)=true) :
    c.fromParty=m.old ∧ c.willGive=true ∧ c.willTake=true ∧
    complete m xs=true ∧ ∀ a ∈ xs, a≠m.old → yes m a m.date sig=true := by
  obtain ⟨_,_,_,_,a,_,w,t,u,_⟩ := (approval_iff ..).mp h
  exact ⟨a,w,t,(partnership ..).mp (by
    obtain ⟨_,_,⟨p,q,z⟩,_⟩ := u
    simp [signedByAll,q,Option.any,List.all_eq_true]; exact z)⟩

def replace (m : Move) (xs : List Person) : Parties.Side :=
  ⟨m.next,others m xs⟩

theorem participants (m xs a) : a ∈ (replace m xs).ids ↔ a=m.next ∨ a ∈ xs ∧ a≠m.old := by
  simp [replace,Parties.Side.ids,others,List.mem_filter]

def substituteParty (r : Right) (m : Move) (c : Bargain) (sig : List Approval) (xs : List Person)
    (p : Option Pact) : Option FileAt :=
  if r.b.conduct=.doAct ∧ r.b.units=c.quantity ∧ m.next≠m.debtor ∧
      supported r m c sig (.joint xs p)=true then some (file r (replace m xs)) else none

theorem group {r m c sig xs p z} (h : substituteParty r m c sig xs p=some z) :
    z=file r (replace m xs) ∧ c.willGive=true ∧ c.willTake=true ∧
    Matches r m ∧ complete m xs=true ∧ m.debtor ∉ xs ∧
    signedByAll m m.date sig (.joint xs p)=true := by
  unfold substituteParty at h
  split at h
  · next a =>
    obtain ⟨_,g,_,_,_,_,u,v,⟨_,_,⟨k,f,w⟩,_⟩,_⟩ := (approval_iff ..).mp a.2.2.2
    obtain ⟨i,j,_⟩ := (joint_iff ..).mp f
    exact ⟨(Option.some.inj h).symm,u,v,g,i,j,by simp [signedByAll,f,Option.any,List.all_eq_true]; exact w⟩
  · contradiction

theorem consent {r m c sig xs p z} (h : substituteParty r m c sig xs p=some z) (all : binding m p=.all) :
    ∀ a ∈ xs, a≠m.old → yes m a m.date sig=true :=
  ((usual _ _ _ _ _ all).mp (group h).2.2.2.2.2.2).2.2

theorem rights {r m c sig xs p z} (h : substituteParty r m c sig xs p=some z) (a) :
    a ∈ z.debt.file.group.holders.ids ↔ a=m.next ∨ a ∈ xs ∧ a≠m.old := by
  rw [(group h).1];exact participants ..


theorem risk {r m c sig xs p z} (h : substituteParty r m c sig xs p=some z) {u v t q out}
    (e : evaluate u v z q t=some out) (k) (a : k=m.next ∨ k∈xs ∧ k≠m.old) :
    Plural.Active.ceiling z.debt (debtor z) k=some r.b.units := by
  have s := everyCeiling _ _ _ _ _ _ e k ((rights h k).2 a)
  rw [(group h).1] at s ⊢
  exact s

theorem paid {r m c sig xs p z} (h : substituteParty r m c sig xs p=some z) {u v t q}
    (e : Balance.check u v z q t m.next=some .closed) :
    ∀ a ∈ xs, a≠m.old → Balance.check u v z q t a=some .closed :=
  fun a i d => Balance.allReleased e a ((rights h a).2 (.inr ⟨i,d⟩))
def clearTape (m : Move) (q : Tape) (t : Moment) :=
  m.date.through t &&
  q.demands.all (fun e => m.date.earlier e.time && e.uid != m.id) &&
  q.handovers.all (fun e => m.date.earlier e.time && e.uid != m.id)

def consult (r m c sig xs p) (u : Plural.Active.Effect) (q : Tape) (t : Moment) (person : Person) := do
  let z ← substituteParty r m c sig xs p
  guard (clearTape m q t)
  Balance.check u .all z q t person

theorem everyone {r m c sig xs p u q t} (h : consult r m c sig xs p u q t m.next=some .closed)
    (a) (i : a∈xs) (d : a≠m.old) :
    consult r m c sig xs p u q t a=some .closed := by
  cases v : substituteParty r m c sig xs p <;> cases g : clearTape m q t <;>
    simp [consult,v,g,guard] at h ⊢
  exact paid v h a i d
end Dogma.Cession.Votes.Outsider

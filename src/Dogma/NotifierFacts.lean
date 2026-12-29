import Dogma.NotifierEvidence




set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Assumption.Inbox.Notifier

def Actual (r a s t) (xs : List Letter) (d : Moment) :=
  ∃ l ∈ xs, Tells r a s t l ∧ l.delivered=some d ∧
      l.sent.through d=true ∧ d.through t=true

def Fact (r a s t xs) (d : Moment) :=
  Actual r a s t xs d ∧ ∀ q, Actual r a s t xs q → d.through q=true

def here (r : Rule) (a : Pact) (s t : Moment) (l : Letter) : Option Moment := do
  if aboutTransfer r a s t l then
    let d ← l.delivered
    if l.sent.through d && d.through t then some d else none
  else none

theorem here_iff (r a s t l d) :
    here r a s t l=some d ↔
    Tells r a s t l ∧ l.delivered=some d ∧ l.sent.through d=true ∧ d.through t=true := by
  rw [←tells_iff]
  cases e : aboutTransfer r a s t l <;> cases q : l.delivered <;>
    simp [here,e,q,and_assoc] <;> (repeat' split) <;> (try simp_all [and_assoc])
  constructor
  · rintro ⟨u,v,rfl⟩;exact ⟨rfl,u,v⟩
  · rintro ⟨rfl,u,v⟩;exact ⟨u,v,rfl⟩

def reported (r a s t) (xs : List Letter) := xs.filterMap (here r a s t)

theorem reported_iff (r a s t xs d) : d ∈ reported r a s t xs ↔ Actual r a s t xs d := by
  have h : d ∈ reported r a s t xs ↔ ∃ l ∈ xs, here r a s t l=some d := by
    induction xs with
    | nil => simp [reported,List.filterMap]
    | cons l xs ih =>
      cases q : here r a s t l <;>
        simp [reported,q,List.filterMap] at ih ⊢ <;> simp [ih,eq_comm]
  simp only [h,Actual,here_iff]

def events (r : Rule) (a : Pact) (es : List Wills.Entry) (t : Moment)
    (p : Clause.Pair) (xs : List Letter) :=
  if a.signers==.debtors && a.clause==.ordinary && a.notBefore.isNone then do
    let s ← Wills.formed .originalParties a es t
    if valid a s (Clause.mandate p) then
      some (Offset.Cut.earliest (reported r a s t xs)) else none
  else none

def Formed (a es t p s) := Open a es t t s ∧ Clause.Covers a s p

theorem events_iff (r a es t p xs d) :
    events r a es t p xs=some (some d) ↔
      ∃ s, Formed a es t p s ∧ Fact r a s t xs d := by
  have self : t.through t=true := by simp [Moment.through_iff]
  cases j : Wills.formed .originalParties a es t with
  | none => simp [events,j,Formed,Open]
  | some y =>
    cases g : valid a y (Clause.mandate p) <;>
      simp [events,j,g,Formed,Open,Fact,self,Option.isNone_iff_eq_none,←Clause.covers_iff,
            Offset.Cut.first,reported_iff,and_assoc]

theorem recorded {r a s t seen xs d} (k : ReceivedBy r a s t seen xs d) :
    Actual r a s t xs d := by
  obtain ⟨l,m,c,_,p,e,_,t⟩ := k
  exact ⟨l,m,c,p,e,t⟩

theorem correct {r a s t seen xs d} (k : First r a s t seen xs d) :
    Fact r a s t xs d := by
  refine ⟨recorded k.2.2.1,?_⟩
  rintro q ⟨l,m,c,p,e,y⟩
  cases w : l.established.through seen with
  | false =>
    have z := k.2.2.2.2 l m c w
    simp only [Moment.through_iff] at z e ⊢
    omega
  | true =>
    have z := k.2.1 l m
    simp [coherent,(tells_iff ..).mpr c,w,p] at z
    exact k.2.2.2.1 _ ⟨l,m,c,w,p,e,z.2.2,y⟩

theorem justified {r a es t seen p xs d}
    (k : read r a es t seen p xs=some (.changed d)) :
    events r a es t p xs=some (some d) := by
  obtain ⟨s,⟨g,h,n,_,f⟩,z,c⟩ := (read_iff ..).mp k
  exact (events_iff ..).mpr ⟨s,⟨⟨g,h,n,by simp [Moment.through_iff],f⟩,z⟩,correct c⟩




theorem evidence (r a s t seen xs d) :
    First r a s t seen xs d ↔
      Fact r a s t xs d ∧ t.through seen=true ∧
      (∀ l ∈ xs, coherent r a s t seen l=true) ∧ ReceivedBy r a s t seen xs d ∧
      ∀ l ∈ xs, Tells r a s t l → l.established.through seen=false → d.through l.sent=true := by
  constructor
  · intro k
    exact ⟨correct k,k.1,k.2.1,k.2.2.1,k.2.2.2.2⟩
  · rintro ⟨f,g,h,n,w⟩
    exact ⟨g,h,n,fun _ k => f.2 _ (recorded k),w⟩

end Dogma.Assumption.Inbox.Notifier

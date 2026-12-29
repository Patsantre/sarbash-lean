import Dogma.PhysicalVisit
import Dogma.Defects


set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace Dogma.Venue.Attend.Cash

structure File where
  c : Case
  complete : Bool
  collection : Option Visit
  deriving DecidableEq, Repr

def ordinary (f : File) :=
  f.complete && f.c.category==.cash && f.c.claim.debtor != f.c.claim.creditor &&
    f.collection.isNone &&
    decide (f.c.creditorHomeAtBirth.address∈answers .explanation .all false f.c)

def Normal (f : File) : Prop :=
  f.complete=true ∧ f.c.category=.cash ∧ f.c.claim.debtor≠f.c.claim.creditor ∧
    f.collection=none ∧ f.c.claim.conduct=.doAct ∧
    (∃ k,f.c.claim.object=.money k) ∧
    ∀ a,Contains .explanation f.c a → a=f.c.creditorHomeAtBirth.address

theorem address (c : Case) (h : c.category=.cash) :
    c.creditorHomeAtBirth.address∈answers .explanation .all false c ↔
    c.claim.conduct=.doAct ∧ (∃ k,c.claim.object=.money k) ∧
      ∀ a,Contains .explanation c a → a=c.creditorHomeAtBirth.address := by
  rw [legal_iff,cash_iff c (.inl h)]
  constructor
  · exact fun ⟨⟨k,m⟩,_,s⟩ => ⟨k,m,s rfl⟩
  rintro ⟨k,m,s⟩
  refine ⟨⟨k,m⟩,?_,fun _ => s⟩
  by_cases j : ∃ a, Contains .explanation c a
  · obtain ⟨a,g⟩ := j
    exact .inl ((s a g) ▸ g)
  exact .inr ⟨j,by simp [Statutory,h]⟩

theorem usualAt (f) : ordinary f=true ↔ Normal f := by
  have n : f.collection.isNone=true ↔ f.collection=none := by
    cases f.collection <;> simp
  by_cases h : f.c.category=.cash
  · simp [ordinary,Normal,h,n,address _ h,and_assoc]
  simp [ordinary,Normal,h]

def expected (f : File) :=
  match f.collection with
  | none => if ordinary f then some (fromDebtor f.c) else none
  | some v => if f.complete && pickup f.c v then some v else none

theorem issued (f v) :
    expected f=some v ↔ (Normal f ∧ v=fromDebtor f.c) ∨
      (f.collection=some v ∧ f.complete=true ∧ pickup f.c v=true) := by
  have h : Normal f → f.collection=none := fun g => g.2.2.2.1
  cases e : f.collection with
  | none => simp [expected,e,Defects.if_result,usualAt,eq_comm (a:=v)]
  | some w =>
    have n : ¬Normal f := fun a => by rw [h a] at e; cases e
    simp [expected,e,Defects.if_result,n]
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩; exact ⟨rfl,i,j⟩
    rintro ⟨rfl,i,j⟩
    exact ⟨⟨i,j⟩,rfl⟩

def seen (f : File) (t : Moment) (e : Item Visit) :=
  (expected f).any fun v => appears f.c t v e

theorem physical (f t e) (h : Normal f) :
    seen f t e=true ↔ e.deal=f.c.claim.deal ∧ e.what=fromDebtor f.c ∧
      f.c.born.through e.time=true ∧ e.time.through t=true := by
  have w := (issued f (fromDebtor f.c)).mpr (.inl ⟨h,rfl⟩)
  simp [seen,w,appears,Option.any,and_assoc]

def travel (f : File) (n : Nat) (rs : Costs.Point.Record) :=
  if ordinary f then Costs.Point.single ⟨f.c.claim,.transport,n⟩ rs else []

theorem charges (f n rs z) :
    z ∈ travel f n rs ↔ Normal f ∧
    Costs.Point.Grounds ⟨f.c.claim,.transport,n⟩ rs z.payer ∧
    z.sum=n ∧ z.why=Costs.Point.found ⟨f.c.claim,.transport,n⟩ rs := by
  cases e : ordinary f <;>
    simp [travel,←usualAt,e,Costs.Point.selected,Costs.Point.assigns]

theorem defaultCost (f n) (h : Normal f) :
    travel f n []=[⟨f.c.claim.debtor,n,[]⟩] := by
  rw [travel,if_pos ((usualAt f).mpr h)]
  rfl

theorem former (c k) (h : complete c k=true) (e : c.category=.cash) :
    Normal ⟨c,k,none⟩ := by
  have u : usual c k=some (fromDebtor c) := by simp [usual,h,e]
  obtain ⟨r,s,_,_,_,_⟩ := (defaultRule ..).mp u
  have v := (location _ _ _ u).1
  exact (usualAt ..).mp
    (by simp [ordinary,r,e,Ne.symm s,show c.creditorHomeAtBirth.address∈
      answers .explanation .all false c from v])
end Dogma.Venue.Attend.Cash

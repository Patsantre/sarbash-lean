import Dogma.Notifier
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Dogma.Assumption.Inbox.Notifier
open Obligations.DebtAssumption

def unresolved (r : Rule) (a : Pact) (s t seen : Moment) (l : Letter) :=
  aboutTransfer r a s t l && !l.established.through seen

def coherent (r : Rule) (a : Pact) (s t seen : Moment) (l : Letter) :=
  !(aboutTransfer r a s t l && l.established.through seen) ||
    (l.sent.through l.established && match l.delivered with
      | none => true
      | some d => l.sent.through d && d.through l.established)

def decideDelivery (r : Rule) (a : Pact) (s t seen : Moment) (xs : List Letter) : Progress :=
  if !t.through seen || !xs.all (coherent r a s t seen) then .impossibleDates else
  let pending := xs.filter (unresolved r a s t seen)
  match Offset.Cut.earliest (gathered r a s t seen xs) with
  | none => if pending.isEmpty then .wait else .unknown
  | some d => if pending.all (fun l => d.through l.sent) then .changed d else .unknown

def First (r a s t seen) (xs : List Letter) (d : Moment) :=
  t.through seen=true ∧ (∀ l ∈ xs, coherent r a s t seen l=true) ∧
    ReceivedBy r a s t seen xs d ∧ (∀ k, ReceivedBy r a s t seen xs k → d.through k=true) ∧
    ∀ l ∈ xs, Tells r a s t l → l.established.through seen=false → d.through l.sent=true

theorem changed_iff (r a s t seen xs d) :
    decideDelivery r a s t seen xs=.changed d ↔ First r a s t seen xs d := by
  have e : First r a s t seen xs d ↔ (t.through seen && xs.all (coherent r a s t seen))=true ∧
      Offset.Cut.earliest (gathered r a s t seen xs)=some d ∧
      (xs.filter (unresolved r a s t seen)).all (fun l => d.through l.sent)=true := by
    simp [First,Offset.Cut.first,List.all_eq_true,gather_iff,List.mem_filter,unresolved,tells_iff,and_assoc]
  rw [e]
  unfold decideDelivery
  dsimp only
  cases p : t.through seen <;> cases q : xs.all (coherent r a s t seen) <;> simp [p,q]
  cases k : Offset.Cut.earliest (gathered r a s t seen xs) with
  | none => simp only; split <;> simp
  | some x =>
    by_cases w : x=d
    · subst x; simp
    · simp only; split <;> simp [w]


def read (r : Rule) (a : Pact) (es : List Wills.Entry) (t seen : Moment)
    (p : Clause.Pair) (xs : List Letter) :=
  if a.signers==.debtors && a.clause==.ordinary && a.notBefore.isNone && t.through seen then
    (Wills.formed .originalParties a es t).map (fun s =>
      if valid a s (Clause.mandate p) then decideDelivery r a s t seen xs else .unknown)
  else none

theorem old (a es t seen p ws xs) :
    read .parties a es t seen p xs=Clause.consider a es t seen p ws xs := by rfl

theorem read_iff (r a es t seen p xs d) :
    read r a es t seen p xs=some (.changed d) ↔
    ∃ s, Open a es t seen s ∧ Clause.Covers a s p ∧ First r a s t seen xs d := by
  have k (s) :
      (if valid a s (Clause.mandate p) then decideDelivery r a s t seen xs else .unknown)=
          Progress.changed d ↔ Clause.Covers a s p ∧ First r a s t seen xs d := by
    cases h : valid a s (Clause.mandate p) <;> simp [h,←Clause.covers_iff,changed_iff]
  cases j : Wills.formed .originalParties a es t <;>
    simp [read,Open,j,Option.map,Option.isNone_iff_eq_none,k,and_assoc]



theorem earlier {r a es t seen p xs d q}
    (h : read .wording a es t seen p xs=some (.changed d))
    (g : read r a es t seen p xs=some (.changed q)) : d.through q=true := by
  obtain ⟨s,⟨_,_,_,_,c⟩,_,_,_,_,first,_⟩ := (read_iff ..).mp h
  obtain ⟨u,⟨_,_,_,_,e⟩,_,_,_,⟨l,m,⟨k,_,z,n,v⟩,b⟩,_⟩ := (read_iff ..).mp g
  have eq : s=u := Option.some.inj (c.symm.trans e)
  subst u
  exact first _ ⟨l,m,⟨k,True.intro,z,n,v⟩,b⟩

end Dogma.Assumption.Inbox.Notifier

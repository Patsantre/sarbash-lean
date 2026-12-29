import Dogma.ConditionalClusterBridge
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Conditions.Relation.Cluster




structure Text where
  target : Bond
  initial : List Bond
  size : Option Nat
  deal : Deal
  since : Moment
  event : Incident
  change : Change
  stop : Moment
  onAct : Bool
  deriving Repr, DecidableEq

def document (x : Layout) (a : Term) (w : Watch) :=
  Text.mk x.target (localRows x a.deal) (if a.changed=.alter then some x.revised else none)
    a.deal a.effective a.content a.changed w.stop w.onAct

structure Record where
  complete : Evidence
  signatures : List (Person × Text)
  deriving Repr, DecidableEq

def confirm (v : Source) (x : Layout) (a : Term) (w : Watch) (d : Record) :=
  let m := document x a w
  if d.complete=.yes ∧ (x.target.debtor,m) ∈ d.signatures ∧
      (x.target.creditor,m) ∈ d.signatures then run v x a w else none

theorem confirm_iff (v x a w d r) : confirm v x a w d=some r ↔
    d.complete=.yes ∧ (x.target.debtor,document x a w) ∈ d.signatures ∧
    (x.target.creditor,document x a w) ∈ d.signatures ∧ Ready v x a w ∧ Rule x a w r := by
  rw [←run_iff]
  simp only [confirm]
  split <;> simp_all

def signed (x : Layout) (a : Term) (w : Watch) : Record :=
  ⟨.yes,[(x.target.debtor,document x a w),(x.target.creditor,document x a w)]⟩

theorem sameTerms (v x a w y t u r)
    (h : confirm v x a w (signed y t u)=some r) :
    x.target=y.target ∧ a.changed=t.changed ∧ a.content=t.content ∧
    w.onAct=u.onAct ∧ w.stop=u.stop ∧ localRows x a.deal=localRows y t.deal ∧
    (a.changed=.alter → x.revised=y.revised) := by
  have one := ((confirm_iff ..).mp h).2.1
  have eq : document x a w=document y t u := by
    simp only [signed,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at one
    exact one.elim And.right And.right
  simp only [document,Text.mk.injEq] at eq
  obtain ⟨e,f,n,_,_,c,b,g,j⟩ := eq
  exact ⟨e,b,c,j,g,f,by intro k; simpa [k,←b] using n⟩

theorem signers (v x a w r) :
    confirm v x a w (signed x a w)=some r ↔ run v x a w=some r := by
  simp [confirm,signed]

end Dogma.Conditions.Relation.Cluster

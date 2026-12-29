import Dogma.Sale
import Dogma.GoodFaith




set_option autoImplicit false
namespace Dogma.Sale

inductive Disposal where | giveBack | pledge
  deriving Repr, DecidableEq

structure ActionOnAsset where
  actor : Person
  thing : Key
  kind : Disposal
  counterparty : Person
  deriving Repr, DecidableEq

structure EndFile where
  sale : DealFile
  termination : Item Unit
  cutoff : Moment
  acts : List (Item ActionOnAsset)
  deriving Repr, DecidableEq

def wind (d : EndFile) : Bool :=
  let s := d.sale.terms
  d.termination.deal == s.deal && d.sale.atTime == d.termination.time &&
    d.termination.time.through d.cutoff && Trace.ordered d.acts &&
    d.sale.events.all (fun e => e.time.earlier d.termination.time && e.uid != d.termination.uid) &&
    d.acts.all (fun h => d.termination.time.earlier h.time && h.uid != d.termination.uid &&
      d.sale.events.all (fun e => e.uid != h.uid)) &&
    d.sale.events.all (fun e => e.uid != s.origin) &&
    d.acts.all (fun e => e.uid != s.origin) && d.termination.uid != s.origin

def givingBack (s : Terms) (a : Item ActionOnAsset) :=
  a.deal == s.deal && a.what.actor == s.buyer && a.what.thing == s.thing &&
    a.what.counterparty == s.seller && a.what.kind == Disposal.giveBack



def burden (s : Terms) (a : Item ActionOnAsset) :=
  a.what.actor == s.buyer && a.what.thing == s.thing && a.what.kind == Disposal.pledge

def beforeHandback (d : EndFile) (atTime : Moment) :=
  !(d.acts.any fun x => givingBack d.sale.terms x && x.time.earlier atTime)

def pending (d : EndFile) :=
  !(d.acts.any fun x => givingBack d.sale.terms x && x.time.through d.cutoff)

def adverse (d : EndFile) :=
  d.acts.any fun x =>
    burden d.sale.terms x && x.time.through d.cutoff && beforeHandback d x.time

def Delivered (s : Terms) (x : Item ActionOnAsset) : Prop :=
  x.deal = s.deal ∧ x.what.actor = s.buyer ∧ x.what.thing = s.thing ∧
  x.what.counterparty = s.seller ∧ x.what.kind = .giveBack

theorem back_iff (s : Terms) (x : Item ActionOnAsset) :
    givingBack s x = true ↔ Delivered s x := by
  simp [givingBack,Delivered,and_assoc]

def StillDue (d : EndFile) : Prop :=
  ¬ ∃ x ∈ d.acts, Delivered d.sale.terms x ∧ x.time.through d.cutoff = true

def Impairs (d : EndFile) : Prop :=
  ∃ z ∈ d.acts, z.what.actor = d.sale.terms.buyer ∧ z.what.thing = d.sale.terms.thing ∧
  z.what.kind = .pledge ∧ z.time.through d.cutoff = true ∧
  ¬ ∃ x ∈ d.acts, Delivered d.sale.terms x ∧ x.time.earlier z.time = true

theorem due_iff (d : EndFile) : pending d = true ↔ StillDue d := by
  rw [pending,Bool.not_eq_true',← Bool.not_eq_true]
  simp only [StillDue,List.any_eq_true,Bool.and_eq_true,back_iff]

theorem impairment_iff (d : EndFile) : adverse d = true ↔ Impairs d := by
  simp only [adverse,List.any_eq_true,Bool.and_eq_true,burden,beq_iff_eq,
             beforeHandback,Bool.not_eq_true',←Bool.not_eq_true,back_iff,Impairs,and_assoc]

def obligation (d : EndFile) : Bond :=
  let s := d.sale.terms
  ⟨d.termination.uid,s.deal,d.termination.uid,.derived s.origin,s.buyer,s.seller,
    .doAct,.thing s.thing,1⟩

structure Exit where
  owner : Person
  outstanding : Option Bond
  badPledge : Bool
  deriving Repr, DecidableEq

def assess (d : EndFile) : Option Exit := do
  let v ← run d.sale
  if wind d && v.article.openAmount == 0 then
    if pending d then some ⟨d.sale.terms.buyer,some (obligation d),adverse d⟩
    else some ⟨d.sale.terms.seller,none,adverse d⟩
  else none

theorem owner_owes (d : EndFile) (bad : Bool) :
    assess d = some ⟨d.sale.terms.buyer,some (obligation d),bad⟩ ↔
    (∃ v, Result d.sale v ∧ v.article.openAmount = 0) ∧ wind d = true ∧
    StillDue d ∧ (bad = true ↔ Impairs d) := by
  simp only [←sale_iff,← due_iff,← impairment_iff,←Bool.eq_iff_iff]
  cases h : run d.sale <;> simp [assess,h,eq_comm (a:=bad)]
  cases hw : wind d <;> cases hp : pending d <;>
    simp [hw,hp,and_assoc,and_left_comm,and_comm]

def pledge (i : Nat) : Item ActionOnAsset := ⟨i,88,⟨3,i⟩,⟨20,6,.pledge,30⟩⟩
def hand (i : Nat) : Item ActionOnAsset := ⟨i,7,⟨3,i⟩,⟨20,6,.giveBack,10⟩⟩
def exampleEnd (xs : List (Item ActionOnAsset)) : EndFile :=
  ⟨{exampleFile [give,pay] with atTime := ⟨3,1⟩},⟨4,7,⟨3,1⟩,()⟩,⟨3,9⟩,xs⟩

theorem after_termination :
    assess (exampleEnd []) = some ⟨20,some (obligation (exampleEnd [])),false⟩ ∧
    assess (exampleEnd [pledge 5]) = some ⟨20,some (obligation (exampleEnd [])),true⟩ ∧
    assess (exampleEnd [pledge 5,hand 6]) = some ⟨10,none,true⟩ ∧
    assess (exampleEnd [hand 5,pledge 6]) = some ⟨10,none,false⟩ ∧
    assess (exampleEnd [hand 5,pledge 5]) = none ∧
    assess {exampleEnd [] with sale := {(exampleEnd []).sale with events := [pay]}} = none := by decide

end Dogma.Sale

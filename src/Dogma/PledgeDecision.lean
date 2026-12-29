import Dogma.PledgeRefusal
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Dogma.Personal.Transfer.Collateral.Damage.Denial

def reason : Effect → Obstacle
  | .declinedAll => .refusedDebt
  | .declinedOwn => .refusedLimit

theorem atSettlement (i v s) :
    (read i v s i.file.payment.move.date).map reason=refused i v s := by
  cases h : i.offer with
  | none => simp [read,refused,h]
  | some o =>
    unfold read refused
    rw [h]
    simp only [debt,whole,limited]
    split
    · rfl
    split <;> rfl


inductive Fault where
  | repeatedId | instrument | otherDebt | notCovered | chronology
  deriving Repr, DecidableEq

def linked (i : Input) : Except Fault Unit :=
  let f := i.file.payment
  let b := f.primary.b
  if !f.i.check.toOption.isSome then .error .instrument
  else if !f.i.selects b.key b.debtor b.creditor then .error .otherDebt
  else if f.active && Inheritance.applies i.file i.data then .ok ()
  else .error .notCovered

def Attached (i : Input) :=
  let f := i.file.payment
  let b := f.primary.b
  Founded f.i ∧ b.debtor=f.i.debtor ∧ b.creditor=f.i.creditor ∧
    (f.i.scope=.specified b.key ∨ f.i.scope=.allExistingAndFuture) ∧
    f.active=true ∧ Inheritance.applies i.file i.data=true

theorem linked_iff (i) : linked i=.ok () ↔ Attached i := by
  let f := i.file.payment
  let b := f.primary.b
  have ok : f.i.check.toOption.isSome=true ↔ Founded f.i := by
    rw [←founded]
    cases f.i.check <;> simp [Except.toOption]
  have check : Attached i ↔ f.i.check.toOption.isSome=true ∧
      f.i.selects b.key b.debtor b.creditor=true ∧ f.active=true ∧
      Inheritance.applies i.file i.data=true := by
    rw [ok,selected]
    simp only [Attached,b,f,and_assoc]
  rw [check]
  change (if !f.i.check.toOption.isSome then Except.error Fault.instrument
    else if !f.i.selects b.key b.debtor b.creditor then .error .otherDebt
    else if f.active && Inheritance.applies i.file i.data then .ok ()
    else .error .notCovered)=.ok () ↔ _
  cases f.i.check.toOption.isSome <;> cases f.i.selects b.key b.debtor b.creditor <;>
    cases f.active <;> cases Inheritance.applies i.file i.data <;> simp

theorem coveredBy (w l i) (plan : readings w l (underlying i)≠[]) : Attached i := by
  obtain ⟨a,b,mem⟩ : ∃ a b, (a,b) ∈ readings w l (underlying i) := by
    cases h : readings w l (underlying i) with
    | nil => contradiction
    | cons x _ => exact ⟨x.1,x.2,List.mem_cons_self ..⟩
  obtain ⟨⟨_,⟨adm,_,_⟩,_⟩,_⟩ := (compare_iff ..).mp (((readings_iff ..).mp mem).1)
  obtain ⟨_,_,e,_⟩ := (ordinary ..).mp adm
  obtain ⟨a,b,_,_,_,_,live,_,_,_,_,_,_,deb,cred,scope⟩ := e
  exact ⟨a,deb,cred,scope,live,b⟩


def Chronology (i : Input) :=
  let m := i.file.payment.move.date
  i.data.signed.through i.facts.starts=true ∧ i.facts.starts.day=i.file.payment.i.effectiveFrom ∧
  i.facts.starts.through m=true ∧ m.through i.file.cut=true ∧ i.data.born.through m=true ∧
  (∀ a, i.data.defaultAt=some a → i.data.born.through a=true) ∧
  ∀ o, i.offer=some o →
    let x := o.request.offered
    i.data.born.through x.time=true ∧
    (x.what.giver=i.file.payment.i.surety → i.data.signed.through x.time=true)

def dated (i : Input) :=
  let m := i.file.payment.move.date
  i.data.signed.through i.facts.starts && i.facts.starts.day==i.file.payment.i.effectiveFrom &&
  i.facts.starts.through m && m.through i.file.cut && i.data.born.through m &&
  (match i.data.defaultAt with
   | none => true
   | some a => i.data.born.through a) &&
  (match i.offer with
   | none => true
   | some o => let x := o.request.offered
               i.data.born.through x.time &&
                 decide (x.what.giver=i.file.payment.i.surety → i.data.signed.through x.time=true))

theorem dated_iff (i) : dated i=true ↔ Chronology i := by
  cases h : i.offer with
  | none => cases e : i.data.defaultAt <;> simp [dated,Chronology,h,e,and_assoc]
  | some o =>
    by_cases eq : o.request.offered.what.giver=i.file.payment.i.surety <;>
      cases e : i.data.defaultAt <;> simp [dated,Chronology,h,e,eq,and_assoc]

def Decision (i : Input) (v : Timing) (s : Size) :=
  if collision i then Except.error Fault.repeatedId
  else match linked i with
    | .error h => .error h
    | .ok _ => if dated i then .ok (read i v s i.file.payment.move.date) else .error .chronology

theorem recognized (i v s e) :
    Decision i v s=.ok e ↔ collision i=false ∧ Attached i ∧ Chronology i ∧ read i v s i.file.payment.move.date=e := by
  rw [←linked_iff,←dated_iff]
  cases h : collision i <;> cases q : linked i <;> cases a : dated i <;> simp [Decision,h,q,a]

theorem progress (i v s t u a) (e : read i v s t=some a) (time : t.through u=true) :
    read i v s u=some a := by
  have more : ∀ o d, Identified i v o d t → Identified i v o d u := by
    rintro o d ⟨m,h,k,r,lt,le⟩
    refine ⟨m,h,k,r,lt,?_⟩
    rw [Moment.through_iff] at le time ⊢
    omega
  cases a with
  | declinedAll =>
    obtain ⟨o,p,h,d,k⟩ := (all_iff ..).mp e
    exact (all_iff ..).mpr ⟨o,p,h,d,more o d k⟩
  | declinedOwn =>
    obtain ⟨q,o,p,fromP,live,own,small,lt,h,d,k⟩ := (own_iff ..).mp e
    exact (own_iff ..).mpr ⟨q,o,p,fromP,live,own,small,lt,h,d,more o d k⟩

theorem cutoff (i v s t o) (k : read i v s t=some .declinedOwn)
    (listed : i.offer=some o) :
    liveAt i.file i.facts.starts o.request.offered.time=true ∧
    Inheritance.Conditions i.file i.data o.request.offered.time ∧
    ∃ d, Identified i v o d t ∧
      (v≠.allRefusals → liveAt i.file i.facts.starts d.when_=true) := by
  obtain ⟨_,x,h,_,live,own,_,_,_,d,g⟩ := (own_iff ..).mp k
  have same := Option.some.inj (h.symm.trans listed)
  subst x
  refine ⟨live,own,d,g,?_⟩
  intro ne
  have hold := g.2.1
  cases v
  · contradiction
  · exact hold.1
  · exact hold.1

theorem decisionAgrees (w l i v s c r) (term : Active c i) (dates : Chronology i)
    (plan : readings w l (underlying i)≠[]) (key : collision i=false) :
    evaluate w l v c s i=.error r ↔ ∃ a, Decision i v s=.ok (some a) ∧ reason a=r := by
  rw [actualRefusal w l v c s i r key term plan,←atSettlement]
  simp only [recognized,dates,key,coveredBy _ _ _ plan,true_and]
  cases read i v s i.file.payment.move.date <;> simp

theorem incomplete (w l i v s c) (key : collision i=false) (term : Active c i)
    (dates : Chronology i) (linkedTo : Attached i) (plan : readings w l (underlying i)=[]) :
    evaluate w l v c s i=.error .noCalculation ∧
    Decision i v s=.ok (read i v s i.file.payment.move.date) := by
  simp [evaluate,key,(window_iff ..).mpr term,plan,recognized,dates,linkedTo,List.isEmpty]

theorem sameDenial (i j : Input) (v s t)
    (file : i.file=j.file) (data : i.data=j.data) (offer : i.offer=j.offer)
    (time : i.facts.starts=j.facts.starts) :
    read i v s t=read j v s t ∧ Decision i v s=Decision j v s := by
  have equal (u : Moment) : read i v s u=read j v s u := by
    simp only [read,file,offer,data,time,debt,limitedAt]
  exact ⟨equal _,by simp only [Decision,collision,offer,file,equal,linked,data,dated,time]⟩

end Dogma.Personal.Transfer.Collateral.Damage.Denial

import Dogma.InternalAgreementPrior


set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Fraction.Cash
open Contract

structure Statement where
  ownPart : Ratio
  people : List Person
  each : Ratio
  together : Ratio
  deriving Repr, DecidableEq

def textInForce (f : Entry) (xs : List Acceptance) (d : Deed) :=
  d.duty==f.b.file && d.payer==f.payer &&
    d.startAt.through f.t && allParties d xs

theorem forPayer (f xs d) : textInForce f xs d=true ↔
    d.duty=f.b.file ∧ d.payer=f.payer ∧
      d.startAt.through f.t=true ∧ allParties d xs=true := by
  simp [textInForce,and_assoc]



def clash (f : Entry) (xs : List Acceptance) (d : Deed) :=
  d.duty.key==f.b.file.key && d.duty.deal==f.b.file.deal && d.duty != f.b.file &&
    d.startAt.through f.t && allParties d xs

theorem inconsistent (f xs d) : clash f xs d=true ↔
    d.duty.key=f.b.file.key ∧ d.duty.deal=f.b.file.deal ∧ d.duty≠f.b.file ∧
    d.startAt.through f.t=true ∧ allParties d xs=true := by
  simp [clash,and_assoc]

def clear (f : Entry) (xs : List Acceptance) :=
  xs.all (fun a => !textInForce f xs a.deed && !clash f xs a.deed)

theorem clear_iff (f xs) : clear f xs=true ↔
    ∀ a∈xs,textInForce f xs a.deed=false ∧ clash f xs a.deed=false := by
  simp [clear,List.all_eq_true]

def atCut (f : Entry) (xs : List Acceptance) :=
  xs.filter fun a => a.signed.through f.t

def duplicate (f : Entry) (xs : List Acceptance) :=
  let xs := atCut f xs
  xs.any fun a =>
    a.deed.duty==f.b.file && a.deed.payer != f.payer &&
    f.b.file.group.payers.member a.deed.payer && allParties a.deed xs &&
    f.terms==.set (accord a.deed xs)

theorem copyOf (f xs) : duplicate f xs=true ↔
    ∃ a∈atCut f xs,a.deed.duty=f.b.file ∧ a.deed.payer≠f.payer ∧
      a.deed.payer∈ids f ∧ allParties a.deed (atCut f xs)=true ∧
      f.terms=.set (accord a.deed (atCut f xs)) := by
  simp [duplicate,List.any_eq_true,Parties.member_iff,ids,and_assoc]



def forActual (f : Entry) (xs : List Acceptance) : Entry :=
  {f with terms:=if duplicate f xs then .ordinary else f.terms}

def inspect (f : Entry) (complete : Evidence) (xs : List Acceptance) :=
  if readyAt (forActual f xs) && Foreign.money f.b.file.object && complete==.yes && clear f xs &&
      f.steps.all (fun e => !insideTransfer f.b.file f.t e)
  then some (Statement.mk (share f) (othersDue f) (share f) (totalBack f)) else none

theorem money (f c xs z) : inspect f c xs=some z ↔
    Basis (forActual f xs) ∧ (∃ n,f.b.file.object=.money n) ∧ c=.yes ∧
    (∀ a∈xs,textInForce f xs a.deed=false ∧ clash f xs a.deed=false) ∧
    (∀ e∈f.steps,insideTransfer f.b.file f.t e=false) ∧
    z=⟨share f,othersDue f,share f,totalBack f⟩ := by
  have a : (readyAt (forActual f xs) && Foreign.money f.b.file.object && c==Evidence.yes && clear f xs &&
      f.steps.all (fun e => !insideTransfer f.b.file f.t e))=true ↔
      Basis (forActual f xs) ∧ (∃ n,f.b.file.object=.money n) ∧ c=.yes ∧
      (∀ a∈xs,textInForce f xs a.deed=false ∧ clash f xs a.deed=false) ∧
      (∀ e∈f.steps,insideTransfer f.b.file f.t e=false) := by
    simp [usable,Foreign.money_iff,clear_iff,List.all_eq_true,and_assoc]
  unfold inspect
  split
  · rename_i h
    obtain ⟨b,m,k,d,t⟩ := a.mp h
    exact ⟨fun v => ⟨b,m,k,d,t,(Option.some.inj v).symm⟩,fun ⟨_,_,_,_,_,v⟩ =>
      congrArg some v.symm⟩
  · rename_i h
    rw [a] at h
    constructor
    · intro z; contradiction
    exact fun ⟨b,m,k,d,t,_⟩ => h ⟨b,m,k,d,t⟩

theorem full {f c xs z} (h : inspect f c xs=some z) :
    z.ownPart=z.each ∧ z.people.length+1=z.each.count ∧ 0<z.each.count ∧
    z.each.count=z.together.count ∧
    z.ownPart.total+z.together.total=f.b.file.face*z.each.count ∧
    (∀ p,p∈z.people ↔ initial (forActual f xs) p=some z.each) := by
  obtain ⟨b,_,_,_,_,rfl⟩ := (money ..).mp h
  obtain ⟨n,k,m⟩ := total (forActual f xs) b
  refine ⟨rfl,number (forActual f xs) b,n,k,m,?_⟩
  intro p
  rw [othersOnly]
  simp only [b,true_and]
  simp [othersDue,forActual,List.mem_filter,share,ids]

theorem blocks {f xs d} (a : textInForce f xs d=true) (c) :
    inspect f c xs=none := by
  have g : allParties d xs=true := ((Bool.and_eq_true ..).mp a).2
  obtain ⟨y,m,_,e,_⟩ := (assent ..).mp g d.duty.group.payers.one (by simp [Parties.Side.ids])
  have b : clear f xs=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have k := ((clear_iff ..).mp h y m).1
    rw [e,a] at k
    contradiction
  simp [inspect,b]
theorem disputed {f xs d} (a : clash f xs d=true) (c) :
    textInForce f xs d=false ∧ inspect f c xs=none := by
  obtain ⟨_,_,ne,_,g⟩ := (inconsistent ..).mp a
  obtain ⟨y,m,_,e,_⟩ := (assent ..).mp g d.duty.group.payers.one (by simp [Parties.Side.ids])
  have b : clear f xs=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have k := ((clear_iff ..).mp h y m).2
    rw [e,a] at k
    contradiction
  simp [textInForce,ne,inspect,b]

theorem unaffected {f : Entry} {xs : List Acceptance} (c) (same : ∀ a∈xs,a.deed.duty=f.b.file ∧ a.deed.payer≠f.payer) :
    inspect f c xs=inspect (forActual f xs) c [] := by
  have k : clear f xs=true := by
    rw [clear_iff]
    intro a m
    obtain ⟨d,h⟩ := same a m
    simp [textInForce,clash,d,h]
  rw [inspect,inspect,k,show clear (forActual f xs) []=true by rfl]
  rfl
end Dogma.Plural.ShareBack.Fraction.Cash

import Dogma.OwnFault




set_option autoImplicit false
namespace Dogma.Defects.OwnFault
open Redress


structure Files where
  about : Chain
  packing : Fault.File
  handover : Fault.File
  deriving DecidableEq, Repr

def Files.atStage (f : Files) : Source → Fault.File
  | .preparation => f.packing
  | .independent => f.handover

def party (x : Input) : Source → Person
  | .preparation => x.c.frame.principal.debtor
  | .independent => x.c.frame.proposal.what.giver



def incident (x : Input) : Source → Incident
  | .preparation => ownIncident x
  | .independent => Actors.incidentFor (Actors.causeAt x.c (.quality .context))
      x.c.frame.proposal.what.giver

def Act (x : Input) : Source → Prop
  | .preparation => x.chain.ceiling < x.chain.pack.what.level
  | .independent => Bad x.c

def action (v : Reading) (x : Input) (g : Source) : Option Incident := do
  let a ← inspect v x
  match g with
  | .preparation => a.ownBreach
  | .independent => return Actors.incidentFor (Actors.causeAt x.c (.quality v)) (← a.forQuality)

theorem action_iff (v x g i) :
    action v x g = some i ↔ Available x ∧ Act x g ∧ i = incident x g := by
  simp only [action,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨a,r,h⟩
    obtain ⟨ok,q,_,o,_⟩ := (inspect_iff ..).mp r
    cases g with
    | preparation => exact ⟨ok,(o i).mp h⟩
    | independent =>
      simp only [q] at h
      exact ⟨ok,defect_of_available x ok,Option.some.inj h.symm⟩
  · rintro ⟨ok,k,rfl⟩
    have e := (entry_iff v x _).mpr ⟨ok,rfl⟩
    refine ⟨⟨quality v x.c,delay x.c,own x,isolate x⟩,by rw [inspect,e]; rfl,?_⟩
    cases g with
    | preparation => exact (own_iff ..).mpr ⟨k,rfl⟩
    | independent => rw [(book v x ok).1]; rfl



def judge (v : Reading) (x : Input) (f : Files) (g : Source) : Option Fault.Result :=
  let a := f.atStage g
  if f.about == x.chain && action v x g == some a.breach then
    some (Fault.resolve .business .text a x.c.asOf)
  else none

def Identified (x : Input) (f : Files) (g : Source) :=
  f.about = x.chain ∧ (f.atStage g).breach = incident x g

theorem judge_iff (v x f g r) :
    judge v x f g = some r ↔ Available x ∧ Act x g ∧ Identified x f g ∧
      Fault.resolve .business .text (f.atStage g) x.c.asOf = r := by
  simp [judge,Identified,action_iff,and_assoc,and_left_comm,and_comm]




structure Expense where
  bond : Bond
  lot : Key
  delivery : Item Delivery
  loss : Loss
  deriving DecidableEq, Repr

def sameExpense (x : Input) (z : Expense) :=
  z.bond == x.c.frame.principal && z.lot == x.chain.lot &&
    z.delivery == x.c.frame.proposal && z.loss.responsibleFor == x.c.frame.principal.debtor &&
    z.delivery.time.through z.loss.atTime && x.expenseId == some z.loss.id

def Related (x : Input) (z : Expense) :=
  z.bond = x.c.frame.principal ∧ z.lot = x.chain.lot ∧
    z.delivery = x.c.frame.proposal ∧ z.loss.responsibleFor = x.c.frame.principal.debtor ∧
    z.delivery.time.through z.loss.atTime = true ∧ x.expenseId = some z.loss.id

theorem expense_iff (x z) : sameExpense x z = true ↔ Related x z := by
  simp [sameExpense,Related,and_assoc]

def lossFor (x : Input) (z : Expense) (g : Source) : Loss :=
  {z.loss with responsibleFor := party x g}



def gross (v : Reading) (x : Input) (f : Files) (z : Expense) (g : Source) :=
  if sameExpense x z && isolate x == some g &&
      (judge v x f g).map Fault.liable == some Evidence.yes then
    consequence (incident x g) x.c.asOf (lossFor x z g) true
  else none

def Due (x : Input) (f : Files) (z : Expense) (g : Source) (b : Bond) :=
  Available x ∧ Origin x g ∧ Identified x f g ∧
    Fault.liable (Fault.resolve .business .text (f.atStage g) x.c.asOf) = .yes ∧
    Related x z ∧ Interest (incident x g) x.c.asOf (lossFor x z g) ∧
    z.loss.id ≠ x.c.frame.principal.key ∧ newDuty (incident x g) (lossFor x z g) = b

theorem gross_iff (v x f z g b) : gross v x f z g = some b ↔ Due x f z g b := by
  have key : (incident x g).debt.key = x.c.frame.principal.key := by cases g <;> rfl
  have liable : (judge v x f g).map Fault.liable = some Evidence.yes ↔
      Available x ∧ Act x g ∧ Identified x f g ∧
      Fault.liable (Fault.resolve .business .text (f.atStage g) x.c.asOf) = .yes := by
    change (Fault.liable <$> judge v x f g) = _ ↔ _
    rw [Option.map_eq_some]
    constructor
    · rintro ⟨r,j,y⟩
      obtain ⟨a,k,i,rfl⟩ := (judge_iff ..).mp j
      exact ⟨a,k,i,y⟩
    · rintro ⟨a,k,i,y⟩
      exact ⟨_,(judge_iff ..).mpr ⟨a,k,i,rfl⟩,y⟩
  rw [gross,if_result,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,beq_iff_eq,
    expense_iff,liable,cause,key]
  constructor
  · rintro ⟨⟨⟨e,s⟩,a,_,i,y⟩,l,_,k,u⟩
    exact ⟨a,(isolate_iff x g a).mp s,i,y,e,l,k,u⟩
  · rintro ⟨a,s,i,y,e,l,k,u⟩
    have act : Act x g := by
      cases g with
      | preparation => exact s.2.2.2.1
      | independent => exact defect_of_available x a
    exact ⟨⟨⟨e,(isolate_iff x g a).mpr s⟩,a,act,i,y⟩,l,rfl,k,u⟩



theorem personal_iff (v x f z b) :
    gross v x f z .preparation = some b ↔
    Available x ∧ Origin x .preparation ∧ Identified x f .preparation ∧ Related x z ∧
      Fault.award .business .text f.packing x.c.asOf z.loss = some b := by
  rw [gross_iff,Fault.attach]
  have eq (r : Related x z) : lossFor x z .preparation = z.loss := by
    simp [lossFor,party,← r.2.2.2.1]
  constructor
  · rintro ⟨a,s,i,y,e,l,k,u⟩
    have j : f.packing.breach = incident x .preparation := i.2
    rw [eq e] at l u
    rw [j]
    exact ⟨a,s,i,e,y,l,k,u⟩
  · rintro ⟨a,s,i,e,y,l,k,u⟩
    have j : f.packing.breach = incident x .preparation := i.2
    rw [j] at l k u
    rw [Due,eq e]
    exact ⟨a,s,i,y,e,l,k,u⟩


theorem third_iff (v x f z b) :
    gross v x f z .independent = some b ↔
    Available x ∧ Origin x .independent ∧ f.about = x.chain ∧ Related x z ∧
    Actors.costOf x.c (.quality v)
      ⟨.transfer z.delivery,f.handover,z.bond⟩ z.loss x.c.frame.proposal.what.giver = some b := by
  rw [gross_iff,Actors.supported]
  constructor
  · rintro ⟨a,s,⟨m,j⟩,y,e,l,k,u⟩
    have out := a.2.2.2.2.2.2.2.2.1
    change f.handover.breach = incident x .independent at j
    refine ⟨a,s,m,e,⟨congrArg Actors.Act.transfer e.2.2.1,e.1⟩,
      (book v x a).1,e.2.2.2.1,out.2.2,j,y,?_,?_,?_⟩
    all_goals simp only [j]; assumption
  · rintro ⟨a,s,m,e,_,_,_,_,j,y,l,k,u⟩
    change f.handover.breach = incident x .independent at j
    change Interest f.handover.breach _ _ at l
    change _ ≠ f.handover.breach.debt.key at k
    change newDuty f.handover.breach _ = _ at u
    rw [j] at l k u
    exact ⟨a,s,⟨m,j⟩,y,e,l,k,u⟩

theorem obligation (v x f z g b) (h : gross v x f z g = some b) :
    b.debtor = party x g ∧ b.creditor = x.c.frame.principal.creditor ∧
    b.deal = x.c.frame.principal.deal ∧ b.source = x.c.frame.principal.key ∧
    b.basis = .derived x.c.frame.principal.key ∧ b.key = z.loss.id ∧
    b.object = .money z.loss.currency ∧ b.units = z.loss.units ∧ 0 < b.units := by
  obtain ⟨_,_,_,_,_,i,_,rfl⟩ := (gross_iff ..).mp h
  have d := i.2.2.1
  have pos := i.2.2.2.2.2.2.2
  cases g <;> exact ⟨rfl,rfl,d,rfl,rfl,rfl,rfl,rfl,pos⟩

theorem oneGround (v w x f f' z g g' b b')
    (h : gross v x f z g = some b) (k : gross w x f' z g' = some b') :
    g = g' ∧ b = b' := by
  obtain ⟨a,s,_,_,_,_,_,rfl⟩ := (gross_iff ..).mp h
  obtain ⟨_,s',_,_,_,_,_,rfl⟩ := (gross_iff ..).mp k
  have j := Option.some.inj (((isolate_iff x g a).mpr s).symm.trans
    ((isolate_iff x g' a).mpr s'))
  exact ⟨j,by rw [j]⟩



theorem oneNumber (v w x f f' z z' g g' b b')
    (h : gross v x f z g = some b) (k : gross w x f' z' g' = some b') :
    z.loss.id = z'.loss.id ∧ b.key = b'.key ∧ g = g' ∧ b.debtor = b'.debtor := by
  obtain ⟨a,s,_,_,e,_,_,rfl⟩ := (gross_iff ..).mp h
  obtain ⟨_,s',_,_,e',_,_,rfl⟩ := (gross_iff ..).mp k
  have same := Option.some.inj (e.2.2.2.2.2.symm.trans e'.2.2.2.2.2)
  have src := Option.some.inj (((isolate_iff x g a).mpr s).symm.trans
    ((isolate_iff x g' a).mpr s'))
  exact ⟨same,same,src,by rw [src]; rfl⟩

end Dogma.Defects.OwnFault

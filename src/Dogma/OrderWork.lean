import Dogma.DeliveryProof


set_option autoImplicit false
namespace Dogma.Redress.Actors.Work
open Actor

structure Job where
  frame : Frame
  personal : List Foreign.Source
  delivered : Bool
  defect : Bool
  due : Moment
  asOf : Moment
  law : Evidence
  deriving DecidableEq, Repr

def tender (x : Job) : Foreign.Tender :=
  {frame:=x.frame,due:=x.due,selectPerson:=x.personal,elsewhereDefective:=x.defect}

def given (x : Job) := x.frame.assigned && x.frame.remote && x.frame.principal.debtor != x.frame.principal.creditor

def compelled (x : Job) := given x && Foreign.must .listed (tender x)

theorem order (x) : given x=true ↔ Commissioned x.frame ∧ Outsider x.frame ∧
    x.frame.principal.debtor≠x.frame.principal.creditor := by
  simp [given,assigned_iff,remote_iff,and_assoc]

theorem take (x : Job) (allWork : x.frame.proposal.what.units=x.frame.principal.units) :
    compelled x=true ↔
      Commissioned x.frame ∧ Outsider x.frame ∧ x.frame.principal.debtor≠x.frame.principal.creditor ∧
      Same x.frame ∧ x.defect=false ∧ x.personal=[] := by
  rw [compelled,Bool.and_eq_true,order,Foreign.required_iff]
  constructor
  · rintro ⟨⟨a,b,j⟩,⟨_,s,d,p,_⟩,_⟩
    exact ⟨a,b,j,s,d,p⟩
  · rintro ⟨a,b,j,s,d,p⟩
    exact ⟨⟨a,b,j⟩,⟨b,s,d,p,Or.inl allWork⟩,.intro .order a⟩

theorem principal (x) (ok : given x=true) :
    x.frame.principal.answer.against≠x.frame.proposal.what.giver ∧
    Trace.Admissible (opened x.frame) ∧
    ∃ z ∈ x.frame.directions, Instruction x.frame.principal x.frame.proposal z ∧
      z.uid≠x.frame.proposal.uid ∧ z.time.earlier x.frame.proposal.time=true :=
  ⟨no_new_debtor x.frame ((remote_iff ..).mpr ((order ..).mp ok).2.1),
    visibleOrder x.frame ((order ..).mp ok).1⟩



def fact (x : Job) (s : Bool) : Defects.Case :=
  ⟨x.frame,x.delivered,x.defect,s,false,x.due,x.asOf⟩

inductive Decision where
  | outside | conflict | unknown | heard (special : Option Bool)
  deriving DecidableEq, Repr

def decideCase (x : Job) (v : Defects.Reading) :=
  if !(given x && Defects.harmKind (fact x false)) then Decision.outside
  else match x.law with
    | .conflict => .conflict
    | .unknown => if v=.literal then .heard none else .unknown
    | .yes => .heard (some true)
    | .no => .heard (some false)



def priorCase (x : Job) (s : Option Bool) := fact x (s.getD false)

def Covered (x : Job) (v : Defects.Reading) (s : Option Bool) :=
  given x=true ∧ Defects.Bad (priorCase x s) ∧
  (x.law=.yes ∧ s=some true ∨ x.law=.no ∧ s=some false ∨
    x.law=.unknown ∧ v=.literal ∧ s=none)

theorem heard (x v s) : decideCase x v=.heard s ↔ Covered x v s := by
  have same : Defects.harmKind (fact x false)=Defects.harmKind (priorCase x s) := rfl
  simp only [decideCase,same,Covered,←Defects.bad_iff]
  cases given x <;> cases Defects.harmKind (priorCase x s) <;> cases x.law <;> cases v <;>
    simp [eq_comm]

def person (x : Job) (v : Defects.Reading) (s : Option Bool) :=
  if s.getD false || v==.literal then x.frame.proposal.what.giver else x.frame.principal.debtor

theorem liability (x v s) (h : decideCase x v=.heard s) :
    against (priorCase x s) (.quality v)=some (person x v s) ∧
    compelled x=false := by
  obtain ⟨g,k,_⟩ := (heard ..).mp h
  obtain ⟨u,o,_⟩ := (order ..).mp g
  have yes := (assigned_iff ..).mpr u
  have other := (remote_iff ..).mpr o
  have bad := (Defects.bad_iff ..).mpr k
  have defect : x.defect=true := k.2.1
  constructor
  · change Defects.quality v (priorCase x s)=_
    rw [Defects.quality,bad]
    cases v <;> cases ht : s.getD false <;>
      simp [Defects.target,Defects.statute,priorCase,fact,yes,other,u.1,person,ht]
  · simp [compelled,Foreign.must,Foreign.usable,tender,defect]

def recover (x : Job) (v : Defects.Reading) (a : Dossier) (l : Loss) (p : Person) :=
  match decideCase x v with
  | .heard s => costOf (priorCase x s) (.quality v) a l p
  | _ => none

theorem recover_iff (x v a l p b) : recover x v a l p=some b ↔
    ∃ s, Covered x v s ∧ p=person x v s ∧ costOf (priorCase x s) (.quality v) a l p=some b := by
  constructor
  · intro h
    unfold recover at h
    cases g : decideCase x v with
    | heard s =>
      rw [g] at h
      refine ⟨s,(heard ..).mp g,?_,h⟩
      exact Option.some.inj (((supported ..).mp h).2.1.symm.trans (liability _ _ _ g).1)
    | _ => simp [g] at h
  · rintro ⟨s,e,_,h⟩
    simp [recover,(heard ..).mpr e,h]

theorem alternatives (x s a l p) :
    costOf (fact x s) (.quality .literal) a l p =
    costOf (fact x (!s)) (.quality .literal) a l p := by
  cases s <;> rfl

theorem incomplete (x v a l p) (law : x.law=.unknown) (h : given x=true)
    (bad : Defects.Bad (fact x false)) :
    (v=.context ∧ decideCase x v=.unknown ∧ recover x v a l p=none) ∨
    (v=.literal ∧ decideCase x v=.heard none ∧
      ∀ s, recover x v a l p=costOf (fact x s) (.quality .literal) a l p) := by
  cases v
  · left; simp [recover,decideCase,h,(Defects.bad_iff ..).mpr bad,law]
  · right
    have q : decideCase x .literal=.heard none := by
      simp [decideCase,h,(Defects.bad_iff ..).mpr bad,law]
    refine ⟨rfl,q,?_⟩
    intro s; rw [recover,q];cases s <;> rfl

theorem dossier (x v a l p b) (h : recover x v a l p=some b) :
    a.act=.transfer x.frame.proposal ∧ a.principal=x.frame.principal ∧
    a.file.breach.debt.debtor=p ∧ b.debtor=p ∧ b.creditor=x.frame.principal.creditor ∧
    b.units=l.units ∧ b.source=x.frame.principal.key ∧ compelled x=false := by
  obtain ⟨s,k,_,z⟩ := (recover_iff ..).mp h
  obtain ⟨⟨j,f⟩,_,_,_,i,_⟩ := (supported ..).mp z
  obtain ⟨r,t,u,_,w,_⟩ := belongs _ _ _ _ _ _ z
  exact ⟨j,f,by rw [i]; rfl,r,t,u,w,(liability _ _ _ ((heard ..).mpr k)).2⟩
end Dogma.Redress.Actors.Work

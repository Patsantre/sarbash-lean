import Dogma.Attribution



set_option autoImplicit false
namespace Dogma.Foreign
open Actor

inductive Source where | law | regulation | contract | essence
  deriving DecidableEq, Repr
inductive Reading where | listed | examples
  deriving DecidableEq, Repr
inductive Reason where | order | overdue | loss | management
  deriving DecidableEq, Repr

def money : Object → Bool
  | .money _ => true
  | _ => false

theorem money_iff (o : Object) : money o = true ↔ ∃ k, o = .money k := by
  cases o <;> simp [money]



structure Threat where
  holder : Person
  owner : Person
  claim : Key
  asset : Key
  enforcementAsset : Key
  atRisk : Bool
  fromEnforcement : Bool
  obligation : Bond
  offer : Item Delivery
  deriving DecidableEq, Repr

def imminent (r : Frame) (h : Threat) :=
  h.holder == r.proposal.what.giver && h.owner == r.principal.debtor &&
  h.claim == r.principal.key && h.asset == h.enforcementAsset && h.atRisk && h.fromEnforcement &&
  h.obligation == r.principal && h.offer == r.proposal

def Danger (r : Frame) (h : Threat) :=
  h.holder = r.proposal.what.giver ∧ h.owner = r.principal.debtor ∧
  h.claim = r.principal.key ∧ h.asset = h.enforcementAsset ∧
  h.atRisk = true ∧ h.fromEnforcement = true ∧
  h.obligation = r.principal ∧ h.offer = r.proposal

theorem danger_iff (r : Frame) (h : Threat) : imminent r h = true ↔ Danger r h := by
  simp [imminent,Danger,and_assoc]

structure Assistance where
  byWhom : Person
  forWhom : Person
  knowsWishes : Bool
  lawful : Bool
  ownRisk : Bool
  returnBenefit : Evidence
  deriving DecidableEq, Repr

def neighbour (r : Frame) (g : Assistance) :=
  g.byWhom == r.proposal.what.giver && g.forWhom == r.principal.debtor &&
  g.knowsWishes && g.lawful && g.ownRisk

def Gesture (r : Frame) (g : Assistance) :=
  g.byWhom = r.proposal.what.giver ∧ g.forWhom = r.principal.debtor ∧
  g.knowsWishes = true ∧ g.lawful = true ∧ g.ownRisk = true

theorem gesture_iff (r : Frame) (g : Assistance) :
    neighbour r g = true ↔ Gesture r g := by simp [neighbour,Gesture,and_assoc]

structure Tender where
  frame : Frame
  due : Moment
  excuseDelay : Bool := false
  selectPerson : List Source := []
  threats : List Threat := []
  assistance : List Assistance := []
  elsewhereDefective : Bool := false
  partRules : List Instalments.Piece := []
  divisible : Bool := true
  allTogether : Bool := false
  deriving DecidableEq, Repr

def Tender.overdue (t : Tender) := money t.frame.principal.object &&
  t.due.earlier t.frame.proposal.time && !t.excuseDelay

def Arrears (t : Tender) := (∃ c, t.frame.principal.object = .money c) ∧
  t.due.earlier t.frame.proposal.time = true ∧ t.excuseDelay = false

theorem arrears_iff (t : Tender) : t.overdue = true ↔ Arrears t := by
  simp [Tender.overdue,money_iff,Arrears,and_assoc]

def grounds (v : Reading) (t : Tender) : List Reason :=
  if t.frame.assigned then [.order] else
    (if t.overdue then [.overdue] else []) ++
    (if t.threats.any (imminent t.frame) then [.loss] else []) ++
    (if v == .examples && t.assistance.any (neighbour t.frame) then [.management] else [])

def Cause (v : Reading) (t : Tender) (a : Reason) : Prop :=
  match a with
  | .order => Commissioned t.frame
  | .overdue => ¬Commissioned t.frame ∧ Arrears t
  | .loss => ¬Commissioned t.frame ∧ ∃ h ∈ t.threats, Danger t.frame h
  | .management => ¬Commissioned t.frame ∧ v = .examples ∧
      ∃ h ∈ t.assistance, Gesture t.frame h

theorem grounds_iff (v : Reading) (t : Tender) (a : Reason) :
    a ∈ grounds v t ↔ Cause v t a := by
  have test (b : Bool) (x : Reason) :
      a ∈ (if b then [x] else []) ↔ b = true ∧ a = x := by
    cases b <;> simp
  unfold grounds
  split
  · next h =>
    rw [assigned_iff] at h
    cases a <;> simp [Cause,h]
  · next h =>
    rw [assigned_iff] at h
    simp only [Joint.append,test,Bool.and_eq_true,List.any_eq_true,danger_iff,gesture_iff,
      arrears_iff,beq_iff_eq]
    cases a <;> simp [Cause,h]

def parts (t : Tender) : Instalments.Case :=
  ⟨t.frame.principal,t.divisible,t.allTogether,false,t.partRules⟩

def inFull (t : Tender) := t.frame.proposal.what.units == t.frame.principal.units

def usable (t : Tender) :=
  t.frame.remote && t.frame.same && !t.elsewhereDefective && t.selectPerson.isEmpty &&
    (inFull t || Instalments.decidePart .ordinary (parts t) t.frame.asDebtor == .mustAccept)

def Proper (t : Tender) :=
  Outsider t.frame ∧ Same t.frame ∧ t.elsewhereDefective = false ∧ t.selectPerson = [] ∧
  (t.frame.proposal.what.units = t.frame.principal.units ∨
    Instalments.Divisible (parts t) t.frame.asDebtor ∧
    ∃ p ∈ t.partRules, Instalments.Matches t.frame.asDebtor p)

theorem usable_iff (t : Tender) : usable t = true ↔ Proper t := by
  have h : t.selectPerson.isEmpty = true ↔ t.selectPerson = [] := by
    cases t.selectPerson <;> simp [List.isEmpty]
  simp [usable,Proper,inFull,remote_iff,same_iff,h,Instalments.required_iff,parts,and_assoc]

def must (v : Reading) (t : Tender) := usable t && !(grounds v t).isEmpty

theorem required_iff (v : Reading) (t : Tender) :
    must v t = true ↔ Proper t ∧ ∃ a, Cause v t a := by
  simp only [must,Bool.and_eq_true,usable_iff,← grounds_iff]
  cases grounds v t with
  | nil => simp [List.isEmpty]
  | cons x xs =>
    have h : ∃ a, a ∈ x::xs := ⟨x,List.mem_cons_self _ _⟩
    rw [iff_true_intro h]
    simp [List.isEmpty]

theorem personal (v : Reading) (t : Tender) (s : Source) (h : s ∈ t.selectPerson) :
    must v t = false := by
  cases he : must v t
  · rfl
  · have f := ((required_iff v t).mp he).1.2.2.2.1
    rw [f] at h
    simp at h



def taken (t : Tender) (accepted : Bool) :=
  t.frame.remote && t.frame.same && accepted

theorem receipt_iff (t : Tender) (b : Bool) :
    taken t b = true ↔ Outsider t.frame ∧ Same t.frame ∧ b = true := by
  simp [taken,remote_iff,same_iff,and_assoc]

def residual (t : Tender) (accepted : Bool) :=
  settle t.frame.principal.units (if taken t accepted then t.frame.proposal.what.units else 0)

def service (isPersonal : Bool) : Tender :=
  {frame:={forDebtor (.service 40) 30 5 100 with directions:=[instruction true false]},
   due:=⟨8,9⟩, selectPerson:=if isPersonal then [.essence] else []}

theorem artist :
    must .listed (service true) = false ∧ must .examples (service true) = false ∧
    must .listed (service false) = true ∧ taken (service true) true = true ∧
    taken (service true) false = false ∧ (residual (service true) true).openAmount = 0 ∧
    (residual (service true) false).openAmount = 100 ∧
    (service true).frame.principal.answer.against ≠ 30 := by decide

end Dogma.Foreign

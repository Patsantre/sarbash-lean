import Dogma.ForfeitWriting
set_option autoImplicit false
namespace Dogma.Forfeit.Law
open Obligations.Penalty (Tariff Selected)
open Writing (Offer Reading Valid)

structure Statute where
  subject : Bond
  cause : Trigger
  minimum : Tariff
  higher : Evidence
  deriving DecidableEq

inductive Ruling where
  | absent | documents | crossing | reductionOpen | chosen (basis : Selected) | atLeast (minimum : Tariff)
  deriving DecidableEq

def within (field observed : Trigger) :=
  field == observed || field == Trigger.any ||
    (field == Trigger.missing && observed == Trigger.delay)

def observed (late : Bool) : Redress.Breach → Option Trigger
  | .missing => some (if late then .delay else .missing)
  | .defective => some .quality
  | .forbidden => some .abstain
  | .none => none

theorem within_iff (g k l o) (h : observed l k = some o) :
    within g o = true ↔ Kind g k l := by
  cases k <;> cases l <;> simp [observed] at h <;> subst o <;> cases g <;> simp [within,Kind]

def enact (x : Statute) (b : Bond) (g : Trigger) :=
  x.subject==b && within x.cause g



def project (a : Offer) (b : Bond) (g : Trigger) :=
  {a with subject:=if a.subject.any (fun r => r.1==b && within r.2 g)
    then [(b,g)] else []}

theorem covered_iff (a b g) :
    Valid (project a b g) b g ↔
    a.debtor = ⟨b.debtor,true⟩ ∧ a.creditor = ⟨b.creditor,true⟩ ∧
    (∃ r ∈ a.subject, r.1 = b ∧ within r.2 g = true) ∧ a.form ≠ .oral ∧ a.other = true := by
  simp [Valid,Writing.Assented,project,List.any_eq_true,and_assoc]
  intro _ _ _ _
  split
  · next h => exact ⟨fun _ => h,fun _ => by simp⟩
  · next h => simp [h]

def unresolvedForm (v : Reading) (x : Statute) (a : Option Offer) :=
  match v,a with
  | .author,some w =>
    if w.tariff.boundedBy x.minimum || x.higher == Evidence.no then
      Ruling.chosen ⟨.statute,x.minimum⟩
    else .atLeast x.minimum
  | _,_ => .documents

def terms (v : Reading) (a : Offer) (b : Bond) (g : Trigger) (p : Evidence) :=
  match Writing.rule v a b g p with
  | .effective => Ruling.chosen ⟨.contract,a.tariff⟩
  | .conflict | .unresolved => .documents
  | _ => .absent

theorem terms_iff (v a b g p o) : terms v a b g p=.chosen o ↔
    Valid a b g ∧ p=.yes ∧ o=⟨.contract,a.tariff⟩ := by
  have e := Writing.effective v a b g p
  cases k : Writing.rule v a b g p <;>
    simp [terms,k] at e ⊢ <;> simp_all [eq_comm (a:=o)]

def floor (s : Tariff) := Ruling.chosen ⟨.statute,s⟩
def higher (a : Tariff) := Ruling.chosen ⟨.increasedStatute,a⟩
def compare (v : Reading) (s a : Tariff) (canRaise : Bool) :=
  if a.boundedBy s then
    if v==Reading.citation && !s.boundedBy a then Ruling.reductionOpen else floor s
  else if !canRaise then floor s
  else if s.boundedBy a then higher a else .crossing

theorem raised (v s a canRaise) : compare v s a canRaise=higher a ↔
    canRaise=true ∧ s.boundedBy a=true ∧ a.boundedBy s=false := by
  cases p : a.boundedBy s <;> cases q : s.boundedBy a <;> cases canRaise <;> cases v <;>
    simp [compare,p,q,floor,higher]
theorem crossed (v s a canRaise) : compare v s a canRaise=.crossing ↔
    canRaise=true ∧ s.boundedBy a=false ∧ a.boundedBy s=false := by
  cases p : a.boundedBy s <;> cases q : s.boundedBy a <;> cases canRaise <;> cases v <;>
    simp [compare,p,q,floor,higher]
theorem reduced (v s a canRaise) : compare v s a canRaise=.reductionOpen ↔
    v=.citation ∧ a.boundedBy s=true ∧ s.boundedBy a=false := by
  cases p : a.boundedBy s <;> cases q : s.boundedBy a <;> cases canRaise <;> cases v <;>
    simp [compare,p,q,floor,higher]
theorem stayed (s a canRaise) : compare .author s a canRaise=floor s ↔
    canRaise=false ∨ a.boundedBy s=true := by
  cases p : a.boundedBy s <;> cases q : s.boundedBy a <;> cases canRaise <;>
    simp [compare,p,q,floor,higher]

def statutory (v : Reading) (s : Statute) (opt : Option Tariff) :=
  match opt with
  | none => [floor s.minimum]
  | some a =>
    if a.boundedBy s.minimum then [compare v s.minimum a false]
    else s.higher.options.map (compare v s.minimum a)

def decideCase (v : Reading) (s : Option Statute) (a : Option Offer) (b : Bond)
    (g : Trigger) (p : Evidence) :=
  let clause := (a.map (fun w => terms v (project w b g) b g p)).getD Ruling.absent
  match s.filter (fun x => enact x b g) with
  | none => [clause]
  | some m => match clause with
    | .chosen z => statutory v m (some z.tariff)
    | .documents => [unresolvedForm v m a]
    | _ => statutory v m none

theorem lawAlone (v s b g p) (h : s.subject=b) (k : within s.cause g=true) :
    decideCase v (some s) none b g p=[floor s.minimum] := by
  simp [decideCase,Option.filter,enact,h,k,statutory]

theorem noLaw (v s b g a p) (h : s.subject≠b ∨ within s.cause g=false) :
    decideCase v (some s) a b g p=decideCase v none a b g p := by
  have e : enact s b g=false := by
    rw [← Bool.not_eq_true]
    simp only [enact,Bool.and_eq_true,beq_iff_eq]
    rintro ⟨l,z⟩
    exact h.elim (· l) (fun f => by rw [f] at z; cases z)
  simp [decideCase,Option.filter,e]

theorem byAgreement (v s b g a o) (h : s.subject=b) (k : within s.cause g=true) (z : Valid (project a b g) b g) :
    o ∈ decideCase v (some s) (some a) b g .yes ↔
    (a.tariff.boundedBy s.minimum=true ∧ compare v s.minimum a.tariff false=o) ∨
    (a.tariff.boundedBy s.minimum=false ∧ ∃ r, s.higher.allows r=true ∧ compare v s.minimum a.tariff r=o) := by
  have e := (terms_iff v (project a b g) b g .yes ⟨.contract,a.tariff⟩).mpr ⟨z,rfl,rfl⟩
  cases d : a.tariff.boundedBy s.minimum <;>
    simp [decideCase,Option.filter,enact,h,k,e,statutory,List.mem_map,Evidence.option_iff,d,eq_comm (a:=o)]

theorem byDefect (v s b g a) (h : s.subject=b) (k : within s.cause g=true) (z : a.form=.oral) :
    decideCase v (some s) (some a) b g .yes=[floor s.minimum] := by
  have f : (project a b g).form = .oral := z
  cases u : Writing.agreed (project a b g) b g <;> cases v <;>
    simp [decideCase,Option.filter,enact,h,k,terms,Writing.rule,u,f,statutory]

theorem minimumOnly (s b g a p) (h : s.subject=b) (k : within s.cause g=true)
    (low : a.tariff.boundedBy s.minimum = true) :
    decideCase .author (some s) (some a) b g p = [floor s.minimum] := by
  have z : (project a b g).tariff = a.tariff := rfl
  cases u : Writing.rule .author (project a b g) b g p <;>
    simp [decideCase,Option.filter,enact,h,k,terms,u,z,statutory,low,unresolvedForm,compare,floor]

def authority (s : Option Statute) := (s.map Statute.higher).getD .unknown
def writingAt (a : Option Offer) (p : Evidence) := if a.isSome then p else .unknown

def compatible (s : Option Statute) (a : Option Offer) (p : Evidence) :=
  authority s != Evidence.conflict && writingAt a p != Evidence.conflict

theorem compatible_iff (s a p) : compatible s a p=true ↔
    ∃ h w, (authority s).allows h=true ∧ (writingAt a p).allows w=true := by
  have known (e : Evidence) : (e != Evidence.conflict)=true ↔ ∃ b, e.allows b=true := by
    cases e <;> decide
  simp only [compatible,Bool.and_eq_true,known]
  exact ⟨fun ⟨⟨h,i⟩,⟨w,j⟩⟩ => ⟨h,w,i,j⟩,fun ⟨h,w,i,j⟩ => ⟨⟨h,i⟩,⟨w,j⟩⟩⟩

def decideDay (v : Reading) (s : Option Statute) (a : Option Offer) (d : Day) (p : Evidence) :=
  if !compatible s a p then [] else
  match observed d.late d.file.breach.kind with
  | none => [Ruling.absent]
  | some g => decideCase v s a d.file.breach.debt g p

theorem byDay (v s a d p g) (k : observed d.late d.file.breach.kind=some g)
    (consistent : compatible s a p=true) :
    decideDay v s a d p = decideCase v s a d.file.breach.debt g p := by
  simp [decideDay,k,consistent]

theorem evidenceFor (v s a d p z) (answered : z ∈ decideDay v s a d p) :
    ∃ h w, (authority s).allows h=true ∧ (writingAt a p).allows w=true := by
  rw [←compatible_iff]
  cases h : compatible s a p <;> simp_all [decideDay]

def endPrice (b : Bond) (g : Trigger) (active : Moment) (endAt : Option Moment)
    (coin : Key) : Ruling → Option Title
  | .chosen z => some ⟨b,g,active,endAt,.money coin,z⟩
  | _ => none

theorem titled (b g t f c r a) : endPrice b g t f c r=some a ↔
    ∃ z, r=.chosen z ∧ a=⟨b,g,t,f,.money c,z⟩ := by
  cases r <;> simp [endPrice,eq_comm (a:=a)]

end Dogma.Forfeit.Law

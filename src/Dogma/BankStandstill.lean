import Dogma.GuaranteeInaction
import Dogma.GuaranteeSuspensionLetter



set_option autoImplicit false

namespace Dogma.Guarantee.Pause.Standstill
open Docket.Advice (Decision Detail declared reasons)
open Inaction (PauseRecord taken)

structure Input where
  file : Maturity.File
  act : PauseRecord
  invoked : List Docket.Indication
  cut : Moment

def Input.caseFile (x : Input) := Maturity.docket x.file
def Input.people (x : Input) := Inaction.parties x.file
def Input.span (x : Input) := Docket.suspension x.caseFile
def Input.decision (x : Input) : Decision := ⟨x.caseFile,x.invoked⟩



def happened (x : Input) :=
  let a := x.act
  let p := x.people
  a.actual == Evidence.yes && a.id != p.request && a.doc == p.doc &&
  a.claim == p.request && a.orderedBy == p.issuer &&
  a.began == x.file.start && a.days == x.file.duration &&
  realPause p x.span && x.file.start.through x.cut

theorem happened_iff (x) : happened x = true ↔
    x.act.actual = .yes ∧ x.act.id ≠ x.people.request ∧ x.act.doc = x.people.doc ∧
    x.act.claim = x.people.request ∧ x.act.orderedBy = x.people.issuer ∧
    x.act.began = x.file.start ∧ x.act.days = x.file.duration ∧
    x.people.issuer ≠ x.people.named ∧ x.people.issuer ≠ x.people.principal ∧
    x.people.named ≠ x.people.principal ∧ 0 < x.file.duration ∧
    (∀ t, x.file.release = some t → x.file.start.earlier t = true) ∧
    x.file.start.through x.cut = true := by
  simp only [happened, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, realPause_iff, and_assoc]
  rfl



structure Order where
  notifyImmediately ::
  issuer : Person
  recipient : Person
  doc : Key
  request : Key
  pauseId : Key
  began : Moment
  explain : Option (List Detail)
  days : Nat
  deriving DecidableEq

def order (x : Input) (p : Person) : Order :=
  .notifyImmediately x.people.issuer p x.people.doc x.people.request x.act.id x.file.start
    (if declared x.decision && !x.invoked.isEmpty then some (reasons x.decision) else none)
    x.file.duration

def orders (x : Input) : List Order :=
  if happened x then [order x x.people.named, order x x.people.principal] else []

theorem issued_iff (x o) : o ∈ orders x ↔ happened x = true ∧
    ∃ p, (p = x.people.named ∨ p = x.people.principal) ∧ o = order x p := by
  cases h : happened x
  · simp [orders,h]
  simp only [orders,h,if_true,true_and,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (e|e)
    · exact ⟨_,.inl rfl,e⟩
    · exact ⟨_,.inr rfl,e⟩
  · rintro ⟨p,rfl|rfl,e⟩
    · exact .inl e
    · exact .inr e

theorem pair_iff (x) : (orders x = [order x x.people.named, order x x.people.principal] ∧
    (order x x.people.named).recipient ≠ (order x x.people.principal).recipient) ↔
    happened x = true := by
  cases h : happened x
  · simp [orders,h]
  obtain ⟨_,_,_,_,_,_,_,_,_,ne,_⟩ := (happened_iff x).mp h
  exact ⟨fun _ => rfl,fun _ => ⟨by simp [orders,h],ne⟩⟩



def ruling (x : Input) : Option (Support × Nat) :=
  if x.file.start.through x.cut && taken x.file x.act then Docket.assess x.caseFile else none

theorem ruling_iff (x s n) : ruling x = some (s,n) ↔
    x.file.start.through x.cut = true ∧ taken x.file x.act = true ∧
    Docket.AtIssue x.caseFile ∧ 0 < n ∧ Docket.justified x.caseFile = s ∧
    ∃ z, Docket.account x.caseFile = some z ∧ z.onDemand = n := by
  rw [← Docket.assessed]
  cases h : x.file.start.through x.cut <;> cases a : taken x.file x.act <;> simp [ruling,h,a]

theorem ruling_started {x s n} (h : ruling x = some (s,n)) : happened x = true := by
  obtain ⟨t,a,atIssue,_⟩ := (ruling_iff ..).mp h
  obtain ⟨r,_,i,d,c,p,b,l,_⟩ := (Inaction.actual ..).mp a
  obtain ⟨_,_,pos,_,release,pn,pg,ng,_⟩ := atIssue
  exact (happened_iff x).mpr ⟨r,i,d,c,p,b,l,Ne.symm ng,Ne.symm pg,Ne.symm pn,pos,release,t⟩

theorem grounded_iff (x n) : ruling x = some (.yes,n) ↔
    x.file.start.through x.cut = true ∧ taken x.file x.act = true ∧
    Docket.AtIssue x.caseFile ∧ 0 < n ∧ (∃ i ∈ x.file.signs, Docket.Reasonable x.caseFile i) ∧
    ∃ z, Docket.account x.caseFile = some z ∧ z.onDemand = n := by
  rw [ruling_iff, Docket.justified_iff]
  rfl



def PossibleGround (d : Docket.Case) (i : Docket.Indication) : Prop :=
  Docket.Relates d i ∧ sign .enumerated (Docket.kind i.topic) i.positive = true ∧
    i.known.through d.start = true ∧ i.reasonable ≠ some false

theorem unsupported_iff (d) : Docket.justified d = .no ↔
    ¬ ∃ i ∈ d.signs, PossibleGround d i := by
  let bs := (Docket.suspension d).grounds
  have subset : bs.any (certain .enumerated .now d.start) = true →
      bs.any (possible .enumerated .now d.start) = true := by
    simp only [List.any_eq_true]
    rintro ⟨i,m,h⟩
    simp [certain] at h
    exact ⟨i,m,by simp [possible,h.1,h.2]⟩
  have k : Docket.justified d = .no ↔ ¬ bs.any (possible .enumerated .now d.start) = true := by
    change support .enumerated .now d.start bs = .no ↔ _
    unfold support
    cases a : bs.any (certain .enumerated .now d.start)
    · cases bs.any (possible .enumerated .now d.start) <;> simp
    · simp [subset a]
  rw [k,List.any_eq_true]
  apply not_congr
  simp only [bs,Docket.suspension,List.mem_map,List.mem_filter,Docket.relates_iff]
  constructor
  · rintro ⟨_,⟨i,⟨m,r⟩,rfl⟩,h⟩
    exact ⟨i,m,r,by simpa [possible,candidate,Docket.basis,and_assoc] using h⟩
  · rintro ⟨i,m,r,h⟩
    exact ⟨_,⟨i,⟨m,r⟩,rfl⟩,by simpa [possible,candidate,Docket.basis,and_assoc] using h⟩



def responsibility (x : Input) : Option (List Person) :=
  match ruling x with
  | some (.no,_) => some [x.people.named,x.people.principal]
  | some (.yes,_) => some []
  | _ => none

theorem liable_iff (x p) : (∃ ps, responsibility x = some ps ∧ p ∈ ps) ↔
    (p = x.people.named ∨ p = x.people.principal) ∧ ∃ n, ruling x = some (.no,n) := by
  cases h : ruling x with
  | none => simp [responsibility,h]
  | some v => obtain ⟨s,n⟩ := v; cases s <;> simp [responsibility,h]

theorem ungrounded_iff (x n) : ruling x = some (.no,n) ↔
    x.file.start.through x.cut = true ∧ taken x.file x.act = true ∧
    Docket.AtIssue x.caseFile ∧ 0 < n ∧ (¬ ∃ i ∈ x.file.signs, PossibleGround x.caseFile i) ∧
    ∃ z, Docket.account x.caseFile = some z ∧ z.onDemand = n := by
  rw [ruling_iff,unsupported_iff]
  rfl

end Dogma.Guarantee.Pause.Standstill

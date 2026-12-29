import Dogma.GuaranteeClosing
import Dogma.OffsetLetter



set_option autoImplicit false
namespace Dogma.Guarantee.End.Accord.Closing.Knowledge
open Offset.Cut (earliest first)
inductive Ground where
  | fact | payment | expiry | will
  deriving DecidableEq
structure Observation where
  guarantee : Key
  byWhom : Person
  atTime : Moment
  learned : Evidence
  reason : Ground
structure Post where
  guarantee : Key
  sender : Person
  recipient : Person
  sent : Moment
  received : Option Moment
  aboutEnd : Bool
  reason : Ground
structure Docket where
  file : File
  records : List Observation
  letters : List Post
  complete : Evidence

def onFile (r : Reading) (x : File) (t : Moment) : Ground → Bool
  | .fact => reasons r x t
  | .payment => paid {used r x with cut:=t}==x.source.limit
  | .expiry => decide ((text x.source).last<t.day)
  | .will => voluntary r x t

theorem implies (r x t k) (h : onFile r x t k=true) : Ended r x t := by
  cases k with
  | fact => exact (reasons_iff ..).mp h
  | payment => exact Or.inl ((beq_iff_eq ..).mp h)
  | expiry => exact Or.inr (Or.inl (of_decide_eq_true h))
  | will => exact Or.inr (Or.inr ((choice_iff ..).mp h))

def known (r : Reading) (d : Docket) (e : Observation) :=
  let x := d.file
  let g := text x.source
  e.guarantee==g.id && e.byWhom==g.parties.guarantor && e.learned==.yes &&
    e.atTime.inside (atIssue x.source) x.source.cut && onFile r x e.atTime e.reason

def expressed (m : Post) : Observation :=
  ⟨m.guarantee,m.sender,m.sent,if m.aboutEnd then .yes else .no,m.reason⟩
def history (d : Docket) := d.records ++ d.letters.map expressed
def dates (r : Reading) (d : Docket) :=
  ((history d).filter (known r d)).map Observation.atTime
def learns (r : Reading) (d : Docket) := earliest (dates r d)
def At (r : Reading) (d : Docket) (t : Moment) :=
  ∃ e ∈ history d, known r d e=true ∧ e.atTime=t
theorem entries (r d t) : t ∈ dates r d ↔ At r d t := by
  simp [dates,At,List.mem_filter,List.mem_map,and_assoc]
theorem learns_iff (r d t) :
    learns r d=some t ↔ At r d t ∧ ∀ u, At r d u → t.through u=true := by
  simp only [learns,Offset.Cut.first,entries]
theorem past (r d t) (h : learns r d=some t) :
    Ended r d.file t ∧ t.through d.file.source.cut=true := by
  obtain ⟨⟨e,_,e1,rfl⟩,_⟩ := (learns_iff ..).mp h
  simp only [known,Bool.and_eq_true,Moment.inside] at e1
  exact ⟨implies _ _ _ _ e1.2,e1.1.2.2⟩

inductive View where | dispatch | arrival
  deriving DecidableEq
def time (v : View) (m : Post) :=
  match v with
  | .dispatch => some m.sent
  | .arrival => m.received
def right (r : Reading) (d : Docket) (m : Post) :=
  known r d (expressed m) && m.recipient==(text d.file.source).parties.principal &&
    m.received.all (fun a => m.sent.through a)
def delivered (r : Reading) (d : Docket) (v : View) (m : Post) :=
  right r d m && (time v m).any (fun a => a.through d.file.source.cut)
def onTime (r : Reading) (d : Docket) (v : View) (limit : Moment) :=
  d.letters.any (fun m => delivered r d v m && (time v m).any (fun a => a.through limit))
theorem rightTime (r d v t) : onTime r d v t=true ↔
    ∃ m ∈ d.letters, known r d (expressed m)=true ∧
      m.recipient=(text d.file.source).parties.principal ∧
      (∀ a, m.received=some a → m.sent.through a=true) ∧
      ∃ a, time v m=some a ∧ a.through d.file.source.cut=true ∧ a.through t=true := by
  have p (m : Post) : (delivered r d v m && (time v m).any (fun a => a.through t))=true ↔
      known r d (expressed m)=true ∧ m.recipient=(text d.file.source).parties.principal ∧
      (∀ a, m.received=some a → m.sent.through a=true) ∧
      ∃ a, time v m=some a ∧ a.through d.file.source.cut=true ∧ a.through t=true := by
    cases k : time v m <;> cases i : m.received <;>
      simp [delivered,right,k,i,Option.any,Option.all,and_assoc]
  simp only [onTime,List.any_eq_true,p]

theorem evidence (r d v t) (h : onTime r d v t=true) :
    ∃ z, learns r d=some z ∧ Ended r d.file z ∧ z.through t=true := by
  obtain ⟨m,i,k,_,b,a,mv,_,atLast⟩ := (rightTime ..).mp h
  have one : At r d m.sent :=
    ⟨expressed m, List.mem_append_of_mem_right _ (List.mem_map.mpr ⟨m,i,rfl⟩),k,rfl⟩
  have early : m.sent.through a=true := by
    cases v with
    | dispatch => simp [time] at mv; rw [mv];simp [Moment.through]
    | arrival => exact b _ mv
  cases e : learns r d with
  | none =>
    have u := (entries ..).mpr one
    rw [(Offset.Cut.empty _).mp e] at u
    contradiction
  | some z =>
    refine ⟨z,rfl,(past _ _ _ e).1,?_⟩
    have w := ((learns_iff ..).mp e).2 _ one
    simp only [Moment.through_iff] at early atLast w ⊢
    omega

end Dogma.Guarantee.End.Accord.Closing.Knowledge

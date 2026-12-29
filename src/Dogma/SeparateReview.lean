import Dogma.SeparatePapers
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
namespace Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate
open Life Life.Ledger Mixed Revision Integrated Common
open Bundle (Rated)
open SecondLook (Primary Coherent)



structure LineReview where
  mail : List Rated
  finding : Finding
  ownReceipts : List Model.Recourse
  unexplained : List Model.Recourse

def line (i : Integrated.Request) (f : Frame) (s : Packet) (q : Question)
    (ys : List Rated) (xs : List Cell) : LineReview :=
  ⟨ys,outcome s q (digest s.asOf ys) xs,assigned i f q xs,missing i f q xs⟩

def lines (v i f s q ys) :=
  (enumerate v s q f.book (digest s.asOf ys)).map
    (List.map (line i f s q ys))

def select (v i f s q ys) :=
  (((lines v i f s q ys).toOption.getD []).filter fun r =>
    decide (r.unexplained = [])).map LineReview.finding

theorem select_iff (v i f s q ys u) :
    u ∈ select v i f s q ys ↔
      PathOK v s q f.book (digest s.asOf ys) u.course ∧ Explained i f q u.course ∧
      u.common = ways s q (digest s.asOf ys) u.course := by
  rcases u with ⟨xs,j⟩
  rw [← enumerate_iff]
  cases g : enumerate v s q f.book (digest s.asOf ys) with
  | error => simp [select,lines,g,Except.map,Except.toOption]
  | ok ts =>
    have rows (r : List (List Cell)) : (∃ ys, r = ys ∧ xs ∈ ys) ↔ xs ∈ r :=
      ⟨fun ⟨_,j,b⟩ => j.symm ▸ b,fun h => ⟨r,rfl,h⟩⟩
    simp only [select,lines,g,Except.map,Except.toOption,Option.getD_some,List.mem_map,
      List.mem_filter,decide_eq_true_eq,Except.ok.injEq,rows]
    constructor
    · rintro ⟨_,⟨⟨a,b,rfl⟩,c⟩,w⟩
      obtain ⟨rfl,rfl⟩ := Finding.mk.inj w
      exact ⟨b,(complete_iff ..).mp c,rfl⟩
    · rintro ⟨b,c,rfl⟩
      exact ⟨_,⟨⟨xs,b,rfl⟩,(complete_iff ..).mpr c⟩,rfl⟩

structure Record where
  sheet : Frame
  problems : List PlanCheck.Issue
  failed : Option Immediate.Fault
  situations : List (List Rated × Except Series.Fault (List LineReview))
  acceptable : List (List Rated × Finding)

def casesOf (v i f s q) (ys : List Rated) :=
  (select v i f s q ys).map fun u => (ys,u)

def publish (v : Reading) (i : Integrated.Request) (f : Frame) (s : Packet) (q : Question) : Record :=
  let ys := options s
  let failures := if !full s then some Immediate.Fault.partialRecord
    else if ys.isEmpty then some Immediate.Fault.clash else none
  ⟨f,f.book.planIssues,failures,ys.map fun a => (a,lines v i f s q a),
    if full s && f.book.planIssues.isEmpty then ys.bind (casesOf v i f s q) else []⟩
def study (v i s q) :=
  (SecondLook.study v i s q, (frame v i s q).map fun f => publish v i f s q)

def Published (v i s q f ys u) :=
  ∃ w, (study v i s q).2 = some w ∧ w.sheet = f ∧ (ys,u) ∈ w.acceptable

theorem listed (v i s q f ys u) : Published v i s q f ys u ↔
    Ready v i s q f ∧ full s = true ∧ f.book.planIssues = [] ∧
    Admissible s ys ∧ u ∈ select v i f s q ys := by
  have inner : Published v i s q f ys u ↔
      Ready v i s q f ∧ (ys,u) ∈ (publish v i f s q).acceptable := by
    simp only [Published,study,Option.map_eq_some',frame_iff]
    constructor
    · rintro ⟨_,⟨a,b,rfl⟩,rfl,m⟩;exact ⟨b,m⟩
    · rintro ⟨b,m⟩;exact ⟨_,⟨f,b,rfl⟩,rfl,m⟩
  have empty (a : List PlanCheck.Issue) : a.isEmpty = true ↔ a = [] := by cases a <;> simp [List.isEmpty]
  rw [inner,← options_iff]
  simp only [publish]
  split
  · next h =>
    simp only [Bool.and_eq_true,empty] at h
    rw [Dogma.Joint.collect]
    simp [casesOf,List.mem_map,h]
  · next h =>
    simp only [Bool.and_eq_true,empty] at h
    simp [and_assoc] at *
    exact fun _ a b _ _ => h a b

theorem criterion (v i s q f ys u) : Published v i s q f ys u ↔
    Ready v i s q f ∧ full s = true ∧ Admissible s ys ∧
    PathOK v s q f.book (digest s.asOf ys) u.course ∧ Explained i f q u.course ∧
    u.common = ways s q (digest s.asOf ys) u.course ∧ Coherent i f.book := by
  rw [listed,select_iff]
  constructor
  · rintro ⟨g,a,b,c,d,e,j⟩
    exact ⟨g,a,c,d,e,j,(SecondLook.plan (SecondLook.primary g)).mp b⟩
  · rintro ⟨g,a,c,d,e,j,k⟩
    exact ⟨g,a,(SecondLook.plan (SecondLook.primary g)).mpr k,c,d,e,j⟩

end Dogma.Repeat.Immediate.SeriesLink.Inbox.Bases.Separate

import Dogma.GuaranteeInjury
import Dogma.GuaranteeNumbered





set_option autoImplicit false
namespace Dogma.Guarantee.Harm.Before

structure Packet where
  copy : Reliance.Delivery
  face : Nat
  f : Call.Request
  marks : List Review.Appearance
  cut : Moment
  closed : Evidence
  baseless : Evidence

def ofFile (x : Injury.File) : Packet :=
  ⟨x.copy,x.face,x.f,x.marks,x.atCut,x.closed,x.baseless⟩

def text (p : Packet) := p.copy.sent.text
def roles (p : Packet) : Pause.Roles :=
  let a := (text p).parties
  ⟨(text p).id,p.f.main.demand,a.guarantor,a.named,a.principal⟩

def received (p : Packet) (t : Moment) :=
  (Review.arrived p.f).any fun u => (Review.point u).earlier t

theorem received_iff (p t) : received p t=true ↔
    ∃ u, Review.arrived p.f=some u ∧ (Review.point u).earlier t=true := by
  cases h : Review.arrived p.f <;> simp [received,h,Option.any]

def filed (p : Packet) :=
  let g := text p
  p.closed==.yes && three g.parties && Call.Bundle.ready p.copy p.f p.face &&
    p.f.main.guarantee==g.id && p.f.main.fromParty==g.parties.named &&
    p.f.main.toParty==g.parties.guarantor && received p p.cut

theorem filed_iff (p) : filed p=true ↔
    p.closed=.yes ∧ three (text p).parties=true ∧
    Call.Bundle.ready p.copy p.f p.face=true ∧ p.f.main.guarantee=(text p).id ∧
    p.f.main.fromParty=(text p).parties.named ∧
    p.f.main.toParty=(text p).parties.guarantor ∧
    ∃ u, Review.arrived p.f=some u ∧ (Review.point u).earlier p.cut=true := by
  simp [filed,received_iff,and_assoc]

def refused (p : Packet) (m : Pause.Letter) :=
  filed p && !Call.Bundle.covers p.copy.sent.filing.required p.f.main.annexes &&
  Pause.refusalNote (roles p) m && received p m.time && m.time.through p.cut

theorem refused_iff (p m) : refused p m=true ↔
    filed p=true ∧ ¬Call.Bundle.Fits p.copy.sent.filing.required p.f.main.annexes ∧
    m.doc=(text p).id ∧ m.request=p.f.main.demand ∧
    m.sender=(text p).parties.guarantor ∧ m.toParty=(text p).parties.named ∧
    m.stated=true ∧ m.hold=false ∧
    (∃ u, Review.arrived p.f=some u ∧ (Review.point u).earlier m.time=true) ∧
    m.time.through p.cut=true := by
  simp [refused,← Call.Bundle.covers_iff,Pause.refusalNote,Pause.sent,roles,received_iff,and_assoc]




def addressed (p : Packet) (k : Key) :=
  let a := p.f.main.annexes.filter fun x => x.kind==k
  let ms := p.marks.filter (Review.Numbered.belongs .demand p.f k)
  a.length==1 && ms.length==1 &&
    ms.all fun m => m.slot==0 && decide (m.dated≤p.f.main.sent.day)

def Address (p : Packet) (k : Key) :=
  (p.f.main.annexes.filter (fun a => a.kind==k)).length=1 ∧
  (p.marks.filter (Review.Numbered.belongs .demand p.f k)).length=1 ∧
  ∀ m ∈ p.marks, Review.selected .demand p.f m=true → m.exhibit=k →
    m.slot=0 ∧ m.dated≤p.f.main.sent.day

theorem addressed_iff (p k) : addressed p k=true ↔ Address p k := by
  simp [addressed,Address,List.all_eq_true,List.mem_filter,Review.Numbered.belongs,
    and_assoc,and_imp]

def marked (p : Packet) (k : Key) (v : Bool) :=
  p.marks.any fun m => Review.Numbered.belongs .demand p.f k m && m.actual==some v

def paper (p : Packet) (k : Key) : Evidence :=
  if !addressed p k then .conflict
  else if marked p k false then .yes
  else if marked p k true then .no else .unknown

theorem paper_iff (p k) : paper p k=.yes ↔ Address p k ∧
    ∃ m ∈ p.marks, Review.selected .demand p.f m=true ∧
      m.exhibit=k ∧ m.slot=0 ∧ m.actual=some false := by
  have h : paper p k=.yes ↔ Address p k ∧ marked p k false=true := by
    cases e : addressed p k <;> cases f : marked p k false <;> cases g : marked p k true <;>
      simp [paper,← addressed_iff,e,f,g]
  rw [h]
  simp only [marked,List.any_eq_true,Review.Numbered.belongs,Bool.and_eq_true,beq_iff_eq,and_assoc]
  exact ⟨fun ⟨a,m,b,s,i,v⟩ => ⟨a,m,b,s,i,(a.2.2 m b s i).1,v⟩,
    fun ⟨a,m,b,s,i,_,v⟩ => ⟨a,m,b,s,i,v⟩⟩

theorem old_ground (x k) : paper (ofFile x) k=.yes ↔
    Address (ofFile x) k ∧ Injury.proved x (.leaf k)=true := by
  rw [paper_iff]
  simp only [Injury.proved,Bool.and_eq_true,List.any_eq_true,beq_iff_eq,and_assoc]
  constructor
  · rintro ⟨a,m,b,s,i,_,v⟩
    have len := a.1
    change (x.f.main.annexes.filter (fun a => a.kind==k)).length=1 at len
    have ex : ∃ t, t ∈ x.f.main.annexes.filter (fun a => a.kind==k) := by
      cases e : x.f.main.annexes.filter (fun a => a.kind==k) with
      | nil => simp [e] at len
      | cons t ts => exact ⟨t,.head _⟩
    simpa only [List.mem_filter,beq_iff_eq] using
      And.intro a (And.intro ex (show ∃ n ∈ x.marks,
        Review.selected .demand x.f n=true ∧ n.exhibit=k ∧ n.actual=some false from ⟨m,b,s,i,v⟩))
  · rintro ⟨a,_,m,b,s,i,v⟩
    exact ⟨a,m,b,s,i,(a.2.2 m b s i).1,v⟩



structure Link where
  doc : Key
  claim : Key
  byWhom : Person
  event : Key
  payer : Person
  kind : Key
  demandCause : Evidence
  paperCause : Evidence

def grounds (p : Packet) (l : Link) : Reasons :=
  ⟨p.baseless==.yes,paper p l.kind==.yes⟩
def causes (p : Packet) (l : Link) : Reasons :=
  ⟨(grounds p l).unreasonable && l.demandCause==.yes,
   (grounds p l).unreliable && l.paperCause==.yes⟩
def linked (p : Packet) (l : Link) :=
  (causes p l).unreasonable || (causes p l).unreliable

def Causal (p : Packet) (l : Link) :=
  (p.baseless=.yes ∧ l.demandCause=.yes) ∨
  (paper p l.kind=.yes ∧ l.paperCause=.yes)

theorem linked_iff (p l) : linked p l=true ↔ Causal p l := by
  simp [linked,causes,grounds,Causal]



def resolved (p : Packet) (l : Link) :=
  let q := paper p l.kind
  p.baseless != .conflict && q != .conflict &&
  l.demandCause != .conflict && l.paperCause != .conflict &&
  (linked p l || ((p.baseless==.no || l.demandCause==.no) &&
                  (q==.no || l.paperCause==.no)))

theorem resolved_iff (p l) : resolved p l=true ↔
    p.baseless≠.conflict ∧ paper p l.kind≠.conflict ∧
    l.demandCause≠.conflict ∧ l.paperCause≠.conflict ∧
    (Causal p l ∨ ((p.baseless=.no ∨ l.demandCause=.no) ∧
                   (paper p l.kind=.no ∨ l.paperCause=.no))) := by
  simp [resolved,linked_iff,and_assoc]

end Dogma.Guarantee.Harm.Before

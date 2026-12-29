import Dogma.NotifierClueTransfer


set_option autoImplicit false
namespace Dogma.NotifierClue.Incoming
open Assumption Assumption.Inbox

def proved (v : View) (m : Notice) : Prop :=
  match v with
  | .facts => True
  | .byDate t => m.established.through t=true

def discard (v : View) (f : Dossier) (m : Notice) : Bool :=
  match m.description,m.delivered with
  | .indirect c,some d => deliveryKnown v m && m.sent.through d && d.through m.established &&
      covered v f.book d && decide (f.deal.ref.incoming ∈ f.book.people) &&
      !possible v f.book d c f.deal.ref.incoming
  | _,_ => false

def Different (v : View) (f : Dossier) (m : Notice) :=
  ∃ c d, m.description=.indirect c ∧ m.delivered=some d ∧ proved v m ∧
    m.sent.through d=true ∧ d.through m.established=true ∧
    Covered v f.book d ∧ f.deal.ref.incoming ∈ f.book.people ∧
    ¬ Compatible v f.book d c f.deal.ref.incoming

theorem discard_iff (v f m) : discard v f m=true ↔ Different v f m := by
  cases a : m.description <;> cases b : m.delivered <;> cases v <;>
    simp [Different,discard,a,b,proved,deliveryKnown,covered_iff,←possible_iff,and_assoc]

theorem incompatible {v f m} (h : Different v f m) :
    Different .facts f m := by
  obtain ⟨c,d,a,b,_,p,q,⟨x,u,r,_⟩,i,z⟩ := h
  refine ⟨c,d,a,b,True.intro,p,q,⟨x,u,r,True.intro⟩,i,?_⟩
  exact fun can => z (fun k l y ⟨g,o,w,_,n⟩ => can k l y ⟨g,o,w,True.intro,n⟩)

theorem preserve {f : Dossier} {m} (a : Names .facts f.book m f.deal.ref.incoming) (v) :
    discard v f m=false := by
  cases e : discard v f m with
  | false => rfl
  | true =>
    obtain ⟨c,d,i,j,_,_,_,_,_,no⟩ := incompatible ((discard_iff ..).mp e)
    simp only [Names,i] at a
    obtain ⟨_,t,ht,a1⟩ := a
    have e1 : t=d := Option.some.inj (ht.symm.trans j)
    subst t
    exact False.elim (no (matches_possible a1.2.2.1))

def relevant (v f) (ms : List Notice) := ms.filter fun m => !discard v f m

theorem inFile (v f ms m) :
    m ∈ relevant v f ms ↔ m ∈ ms ∧ ¬ Different v f m := by
  simp [relevant,List.mem_filter,←discard_iff]

theorem present {f} {ms : List Notice} {m} (j : m ∈ ms) (a : Admits .certain .facts f m) (v) :
    m ∈ relevant v f ms := List.mem_filter.mpr ⟨j,by simp [preserve a v]⟩

def effective (f : Dossier) (ms : List Notice) (t : Moment) :=
  transfer f (relevant .facts f ms) t
def evidenced (f : Dossier) (ms : List Notice) (t seen : Moment) :=
  known f (relevant (.byDate seen) f ms) t seen

theorem effective_iff (f ms t d) :
    effective f ms t=some (.changed d) ↔
    t.through f.completeThrough=true ∧
    ∃ s, Notifier.Formed f.deal f.votes t f.consent s ∧
      Arrived .certain f ms s t d ∧
      ∀ q, Arrived .inclusive f (relevant .facts f ms) s t q → d.through q=true := by
  rw [effective, transfer_iff]
  have eq (s) : Arrived .certain f (relevant .facts f ms) s t d ↔ Arrived .certain f ms s t d := by
    constructor
    · rintro ⟨m,n,a,r⟩
      exact ⟨m,((inFile ..).mp n).1,a,r⟩
    · rintro ⟨m,n,a,r⟩
      exact ⟨m,present n a _,a,r⟩
  simp only [eq]

theorem evidenced_iff (f ms t seen d) :
    evidenced f ms t seen=some (.changed d) ↔
    t.through f.completeThrough=true ∧
    ∃ s, Notifier.Formed f.deal f.votes t f.consent s ∧ t.through seen=true ∧
      Established .certain f ms s t seen d ∧
      (∀ q, Established .inclusive f (relevant (.byDate seen) f ms) s t seen q →
        d.through q=true) ∧
      Safe .inclusive f (relevant (.byDate seen) f ms) s t seen d := by
  rw [evidenced,known_iff]
  have eq (s) : Established .certain f (relevant (.byDate seen) f ms) s t seen d ↔
      Established .certain f ms s t seen d := by
    constructor
    · rintro ⟨m,n,a,r⟩
      exact ⟨m,((inFile ..).mp n).1,a,r⟩
    · rintro ⟨m,n,a,r⟩
      exact ⟨m,present n (names_fact (v:=.byDate seen) a) _,a,r⟩
  simp only [eq]

theorem narrower {v f ms m} (h : m ∈ relevant .facts f ms) :
    m ∈ relevant v f ms := by
  obtain ⟨x,y⟩ := (inFile ..).mp h
  exact (inFile ..).mpr ⟨x,fun z => y (incompatible z)⟩

theorem real {f ms t seen d} (h : evidenced f ms t seen=some (.changed d)) :
    effective f ms t=some (.changed d) := by
  obtain ⟨r,s,g,⟨m,w,a,k⟩,b⟩ :=
    (transfer_iff ..).mp (justified (ms:=relevant (.byDate seen) f ms) h)
  apply (effective_iff ..).mpr
  refine ⟨r,s,g,⟨m,((inFile ..).mp w).1,a,k⟩,?_⟩
  rintro q ⟨n,l,z⟩
  exact b q ⟨n,narrower l,z⟩

theorem stable {f ms t d} (h : transfer f ms t=some (.changed d)) :
    effective f ms t=some (.changed d) := by
  obtain ⟨r,s,g,a,b⟩ := (transfer_iff ..).mp h
  refine (effective_iff ..).mpr ⟨r,s,g,a,?_⟩
  rintro q ⟨n,l,z⟩
  exact b q ⟨n,((inFile ..).mp l).1,z⟩

theorem stableKnown {f ms t seen d} (h : known f ms t seen=some (.changed d)) :
    evidenced f ms t seen=some (.changed d) := by
  obtain ⟨r,s,g,l,a,b,c⟩ := (known_iff ..).mp h
  refine (evidenced_iff ..).mpr ⟨r,s,g,l,a,?_,?_⟩
  · rintro q ⟨n,h1,z⟩
    exact b q ⟨n,((inFile ..).mp h1).1,z⟩
  · exact fun m hm => c m ((inFile ..).mp hm).1
end Dogma.NotifierClue.Incoming

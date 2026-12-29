import Dogma.Plural
import Dogma.TimeRule
import Dogma.Shop
set_option autoImplicit false

namespace Dogma.CommonFrame
open Plural




structure Relation where
  file : Plural.File
  mode : Mode

def along (a : Relation) (d k : Person) : Bond :=
  {a.file.route d k with conduct:=a.mode}

def address (s : Parties.Side) (p : Person) :=
  Position.addressed (.relative s.one s.others) p

theorem relative (s : Parties.Side) (p : Person) : address s p=true ↔ p∈s.ids := by
  rw [address,Position.scope_iff,Parties.Side.ids,List.mem_cons]

def describes (a : Relation) (x : Demand) :=
  wellFormed a.file && address a.file.group.payers x.against &&
  address a.file.group.holders x.byWhom && (along a x.against x.byWhom).matches x

def Describes (a : Relation) (x : Demand) : Prop :=
  Frame a.file ∧ x.against∈a.file.group.payers.ids ∧ x.byWhom∈a.file.group.holders.ids ∧
  x.conduct=a.mode ∧ x.object=a.file.object ∧ x.quantity=a.file.face

theorem describes_iff (a x) : describes a x=true ↔ Describes a x := by
  simp only [describes,Bool.and_eq_true,frame_iff,relative,exact_request]
  rw [eq_comm]
  cases x
  simp [Describes,Bond.answer,along,File.route,and_assoc]

theorem persons (a : Relation) (d k : Person) :
    (∃ m o n, describes a ⟨k,d,m,o,n⟩=true) ↔
      Frame a.file ∧ external a.file d k=true := by
  simp only [describes_iff,Describes,endpoints]
  constructor
  · rintro ⟨_,_,_,g,h,j,_⟩
    exact ⟨g,h,j⟩
  · rintro ⟨g,h,j⟩
    exact ⟨a.mode,a.file.object,a.file.face,g,h,j,rfl,rfl,rfl⟩

theorem exists_iff (a : Relation) :
    (∃ x, describes a x=true) ↔ Frame a.file := by
  constructor
  · rintro ⟨x,h⟩
    exact ((describes_iff a x).mp h).1
  · intro h
    obtain ⟨d,k,e⟩ := inhabited a.file
    obtain ⟨m,o,n,w⟩ := (persons a d k).mpr ⟨h,e⟩
    exact ⟨⟨k,d,m,o,n⟩,w⟩

theorem twoSides (a : Relation) (x : Demand) (h : describes a x=true) :
    x.against ≠ x.byWhom ∧
    (∀ s, internal a.file s x.against x.byWhom=false) ∧
    (along a x.against x.byWhom).answer=x ∧
    ∀ y, describes a y=true → (y.against=x.against ∧ y.byWhom=x.byWhom → y=x) := by
  have w := (describes_iff a x).mp h
  have out := separate a.file w.1 x.against x.byWhom
    ((endpoints ..).mpr ⟨w.2.1,w.2.2.1⟩)
  have e := (exact_request ..).mp (Bool.and_eq_true _ _ |>.mp h).2
  refine ⟨out.1,out.2,e,?_⟩
  rintro y t ⟨d,k⟩
  have ey := (exact_request (along a y.against y.byWhom) y).mp (Bool.and_eq_true _ _ |>.mp t).2
  rw [d,k] at ey
  exact ey.symm.trans e

def based (a : Relation) (g : Ground) := {a with file:={a.file with basis:=g}}

theorem anyGround (a : Relation) (g : Ground) (x : Demand) :
    describes (based a g) x=describes a x := rfl



def offer (a : Relation) (x : Demand) (v : Standard.Reading)
    (places : List Standard.Rule) (when : Timing.Window) (e : Quality.Event) : Bool :=
  describes a x && Timing.timelyTender v (along a x.against x.byWhom) places when e

theorem offered (a x v places w e) :
    offer a x v places w e=true ↔
    Describes a x ∧ w.start ≤ e.act.time.day ∧ e.act.time.day ≤ w.last ∧
    e.act.deal=a.file.deal ∧ e.act.what.forKey=a.file.key ∧
    x.against=e.act.what.giver ∧ x.byWhom=e.act.what.recipient ∧
    a.mode=.doAct ∧ a.file.object=e.act.what.object ∧
    e.act.what.units=a.file.face ∧ Standard.Allowed v places e.place := by
  simp only [offer,Bool.and_eq_true,describes_iff,Timing.tender_iff,Qualifies,Owes,
    along,File.route,and_assoc,eq_self_iff_true,true_and]
  constructor
  · rintro ⟨s,j,k,l,m,n,o,p,q,_,u,v⟩
    exact ⟨s,j,k,l,m,n,o,p,q,u,v⟩
  · rintro ⟨s,j,k,l,m,n,o,p,q,u,v⟩
    exact ⟨s,j,k,l,m,n,o,p,q,u.symm ▸ s.1.2.2.2,u,v⟩

theorem tenderIndependent (a g x v places w e) :
    offer (based a g) x v places w e=offer a x v places w e := rfl

end Dogma.CommonFrame

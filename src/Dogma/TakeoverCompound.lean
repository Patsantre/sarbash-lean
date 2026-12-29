import Dogma.TakeoverPhrase
import Dogma.TakeoverRelease



set_option autoImplicit false
namespace Dogma.Assumption.Takeover.Compound
open Voice
open Life.Transfer (Priority)

structure Page (α : Type) where
  item : α
  hasSubsidiary : Bool

def both {α : Type} (xs : List (Page α)) :=
  (xs.filter Page.hasSubsidiary).map Page.item

theorem attached {α : Type} (xs : List (Page α)) (m) :
    m∈both xs ↔ (⟨m,true⟩ : Page α)∈xs := by
  simp only [both,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨x,u⟩,⟨h,e⟩,g⟩
    change u=true at e
    change x=m at g
    rwa [← g,← e]
  intro h
  exact ⟨⟨m,true⟩,⟨h,rfl⟩,rfl⟩

structure Record where
  text : Text
  scope : Scope
  signed : List (Page Signature)
  letters : List (Page Answer)
  complete : Evidence
  cut : Moment
  seen : Moment

def file (x : Record) : Voice.File :=
  ⟨x.scope,x.text,both x.signed,⟨both x.letters,x.complete⟩,x.cut,x.seen⟩

inductive Effect where
  | known (modes : List Word.Status)
  | openAnswer (reason : Voice.Result)
  deriving DecidableEq, Repr

def read (v : Reading) (w : Word.View) (p : Priority) (o : Opinion) : Effect :=
  match o with
  | .refused => .known (Word.effects w true false)
  | .agreed => .known (Word.effects w (Word.interpret ⟨true,true,false⟩ p).1
       (Word.interpret ⟨true,true,false⟩ p).2)
  | .silent => if v=.veto then .known (Word.effects w (Word.interpret ⟨true,true,false⟩ p).1
       (Word.interpret ⟨true,true,false⟩ p).2) else .openAnswer .assentMissing
  | .uncertain => .openAnswer .uncertain
  | .conflict => .openAnswer .conflict

def result (x : Record) (u : From) (v w p) :=
  (hear (file x) u).map fun r => read v w p r.2

def Stands (v : Reading) (o : Opinion) :=
  o=.agreed ∨ o=.silent ∧ v=.veto

theorem two (v w p o ms) :
    read v w p o=.known ms ↔
    (Stands v o ∧ Word.choose w ⟨true,true,false⟩ p=some ms) ∨
    (o=.refused ∧ Word.choose w ⟨true,true,true⟩ p=some ms) := by
  cases o <;> cases v <;> simp [read,Stands,Word.choose,Life.Transfer.Clauses.allowed]
  all_goals rfl

theorem casesOf (x u v w p r) : result x u v w p=some r ↔
    ∃ d o, Voice.Valid (file x) u d ∧ judge (file x) u d=o ∧ read v w p o=r := by
  unfold result
  constructor
  · cases h : hear (file x) u with
    | none => simp
    | some pair =>
      rcases pair with ⟨d,o⟩
      obtain ⟨a,b⟩ := (review ..).mp h
      exact fun z => ⟨d,o,a,b,Option.some.inj z⟩
  rintro ⟨d,o,a,b,rfl⟩
  rw [(review _ _ d o).mpr ⟨a,b⟩]
  rfl

theorem signed (x u v w p r) (h : result x u v w p=some r) :
    x.text.clause=.release ∧ ∀ k,k=x.text.ref.creditor ∨ k=x.text.ref.incoming →
      ∃ m, (⟨m,true⟩ : Page Signature) ∈ x.signed ∧ m.text=x.text ∧
        m.time.through x.cut=true ∧ m.who=k := by
  obtain ⟨d,o,a,b,_⟩ := (casesOf ..).mp h
  obtain ⟨_,y,_⟩ := Voice.binding _ _ _ _ ((review ..).mpr ⟨a,b⟩)
  obtain ⟨_,c,_,cl,_⟩ := a
  refine ⟨cl,?_⟩
  intro k j
  obtain ⟨m,l,t,q,z⟩ := y k j
  have g := c.2.1
  refine ⟨m,(attached ..).mp l,t,?_,z⟩
  change d.through x.cut=true at g
  simp only [Moment.through_iff] at g q ⊢
  omega

theorem priority (v p o) :
    (read v .context p o=.known [.secondary] ↔
      o=.refused ∨ Stands v o ∧ p=.subsidiaryFirst) ∧
    (read v .context p o=.known [.released] ↔ Stands v o ∧ p=.releaseFirst) ∧
    (read v .context p o=.known [] ↔ Stands v o ∧ p=.unresolved) ∧
    (read v .inclusive p o=.known [] ↔ o=.refused ∨ Stands v o) ∧
    read v .exclusive p o=read v .inclusive p o := by
  unfold Stands
  cases o <;> cases v <;> cases p <;> decide
end Dogma.Assumption.Takeover.Compound

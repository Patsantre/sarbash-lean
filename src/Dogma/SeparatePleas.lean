import Dogma.VaryingSides
import Dogma.DefenceScope



set_option autoImplicit false
namespace Dogma.Plural.Defence.Personal
open Parties

inductive Fact where
  | invalid
  | elapsed (interrupted : Bool)
  deriving Repr, DecidableEq

structure Basis where
  debt : Key
  source : Key
  holder : Person
  scope : Scope
  fact : Fact
  deriving Repr, DecidableEq

def reason (a : Item Basis) : Reason :=
  let p := match a.what.fact with
    | .invalid => Point.void true
    | .elapsed b => Point.timeBar true b
  ⟨a.what.debt,a.deal,a.what.holder,a.what.scope,p⟩

structure Statement where
  docket : Option Key
  ground : Key
  who : Person
  about : Person
  recorded : Option Moment
  deriving Repr, DecidableEq

structure Case where
  file : File
  creditor : Person
  docket : Key
  opened : Moment
  cut : Moment
  facts : List (Item Basis)
  filings : List (Item Statement)

def grounds (c : Case) := c.facts.filter fun a => a.time.through c.cut
def heard (c : Case) := c.filings.filter fun a => a.time.through c.cut

def ready (c : Case) (d : Person) :=
  wellFormed c.file && external c.file d c.creditor &&
    Trace.ordered (grounds c) && Trace.ordered (heard c) &&
    (grounds c).all (fun a => (heard c).all (fun x => x.uid != a.uid && x.time != a.time))

def applicable (c : Case) (d : Person) (a : Item Basis) :=
  a.what.source==c.file.source && a.what.holder==c.creditor &&
    owns c.file c.cut d (reason a)

def filed (c : Case) (d : Person) (a : Item Basis) (x : Item Statement) :=
  x.deal==c.file.deal && x.what.docket==some c.docket && x.what.ground==a.uid &&
    x.what.who==d && x.what.about==d && c.opened.through x.time && a.time.earlier x.time

def entered (c : Case) (x : Item Statement) :=
  x.what.recorded.any fun t => x.time.through t && t.through c.cut

theorem filed_iff (c d a x) : filed c d a x=true ↔
    x.deal=c.file.deal ∧ x.what.docket=some c.docket ∧ x.what.ground=a.uid ∧
    x.what.who=d ∧ x.what.about=d ∧ c.opened.through x.time=true ∧
    a.time.earlier x.time=true := by
  simp [filed,and_assoc]

theorem protected_iff (c d a) : applicable c d a=true ↔
    a.what.source=c.file.source ∧ a.what.holder=c.creditor ∧ Own c.file c.cut d (reason a) := by
  simp [applicable,owns_iff,and_assoc]

inductive Stage where
  | ordinary | invalid | openPlea | stated | recorded
  deriving Repr, DecidableEq

def onlyBar (a : Item Basis) := a.what.fact==.elapsed false

def validStatement (c : Case) (d : Person) (a : Item Basis) (register : Bool) :=
  onlyBar a && (heard c).any fun x => filed c d a x && (!register || entered c x)

def standing (c : Case) (d : Person) (xs : List (Item Basis)) : Stage :=
  let relevant := xs.filter (applicable c d)
  if relevant.any (fun x => x.what.fact==.invalid) then .invalid
  else if relevant.any (fun a => validStatement c d a true) then .recorded
  else if relevant.any (fun a => validStatement c d a false) then .stated
  else if relevant.any onlyBar then .openPlea
  else .ordinary

def inspect (c : Case) (d : Person) :=
  if ready c d then some (standing c d (grounds c)) else none

theorem personal (c d) (a : Item Basis) (xs : List (Item Basis)) (k : a.what.scope=.parties [d]) (q : Person) (other : q≠d) :
    standing c q (a::xs)=standing c q xs := by
  have no := excluded c.file c.cut q (reason a) [d] k (by simp [other])
  have u : applicable c q a=false := by simp [applicable,no]
  simp [standing,u]

theorem unchanged (c : Case) (a : Item Basis) (d q s t) (k : a.what.scope=.parties [d]) (other : q≠d)
    (new : inspect {c with facts:=a::c.facts} q=some s) (old : inspect c q=some t) :
    s=t := by
  unfold inspect at new old
  split at new <;> try contradiction
  split at old <;> try contradiction
  rw [←Option.some.inj new,←Option.some.inj old]
  change standing c q ((a::c.facts).filter (fun x => x.time.through c.cut))=standing c q (grounds c)
  cases h : a.time.through c.cut <;> simp [h,grounds,personal c d a _ k q other]

theorem arbitrary_position (c d q pre post) (a : Item Basis)
    (k : a.what.scope=.parties [d]) (other : q≠d) :
    standing c q (pre ++ a::post)=standing c q (pre ++ post) := by
  have no := excluded c.file c.cut q (reason a) [d] k (by simp [other])
  have u : applicable c q a=false := by simp [applicable,no]
  have h : List.filter (applicable c q) (pre ++ a::post) =
      List.filter (applicable c q) (pre ++ post) := by
    induction pre with
    | nil => simp [u]
    | cons p xs ih => cases e : applicable c q p <;> simp [e,ih]
  simp only [standing,h]

theorem invalid_iff (c d) : inspect c d=some .invalid ↔ ready c d=true ∧
    ∃ a ∈ grounds c, applicable c d a=true ∧ a.what.fact=.invalid := by
  have why (a b k l m : Bool) :
      (if a then some (if b then Stage.invalid else if k then .recorded else
        if l then .stated else if m then .openPlea else .ordinary) else none)=some .invalid ↔
        a=true ∧ b=true := by
    cases a <;> cases b <;> cases k <;> cases l <;> cases m <;> decide
  simp only [inspect,standing]
  rw [why]
  simp [List.any_eq_true,List.mem_filter,and_assoc]

theorem chosen (a b k l m : Bool) :
    (if a then some (if b then Stage.invalid else if k then .recorded else
      if l then .stated else if m then .openPlea else .ordinary) else none)=some .recorded ↔
      a=true ∧ ¬b=true ∧ k=true := by
  cases a <;> cases b <;> cases k <;> cases l <;> cases m <;> decide

theorem registered (c d) : inspect c d=some .recorded ↔
    ready c d=true ∧
    ¬(∃ a ∈ grounds c, applicable c d a=true ∧ a.what.fact=.invalid) ∧
    ∃ a ∈ grounds c, applicable c d a=true ∧ a.what.fact=.elapsed false ∧
      ∃ x ∈ heard c, filed c d a x=true ∧
        ∃ t, x.what.recorded=some t ∧ x.time.through t=true ∧ t.through c.cut=true := by
  simp only [inspect,standing]
  have u (x : Item Statement) : entered c x=true ↔
      ∃ t, x.what.recorded=some t ∧ x.time.through t=true ∧ t.through c.cut=true := by
    cases e : x.what.recorded <;> simp [entered,e,Option.any]
  have h (p : Item Basis → Bool) :
      ((grounds c).filter (applicable c d)).any p=true ↔
        ∃ a ∈ grounds c, applicable c d a=true ∧ p a=true := by
    simp [List.any_eq_true,List.mem_filter,and_assoc]
  rw [chosen]
  simp only [h,validStatement,onlyBar,Bool.and_eq_true,Bool.not_true,Bool.false_or,
    List.any_eq_true,beq_iff_eq,u,List.mem_filter,and_assoc]
end Dogma.Plural.Defence.Personal

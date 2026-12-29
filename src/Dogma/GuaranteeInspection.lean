import Dogma.GuaranteeWindow
import Dogma.EventKeys
set_option autoImplicit false
namespace Dogma.Guarantee.Review
open Guarantee.Call
inductive Source where | demand | issued deriving Repr, DecidableEq
structure Appearance where
  exhibit : Key
  demand : Key
  guarantee : Key
  issuedWith : Bool
  filedWith : Bool
  form : Bool
  contents : Bool
  particulars : Bool
  dated : Nat
  actual : Option Bool

  slot : Nat := 0
def selected (v : Source) (f : Request) (a : Appearance) :=
  a.guarantee==f.main.guarantee && match v with
    | .demand => a.filedWith && a.demand==f.main.demand
    | .issued => a.issuedWith
def sound (earliest : Option Nat) (a : Appearance) :=
  a.form && a.contents && a.particulars && earliest.all (fun n => decide (n≤a.dated))
def test (v : Source) (f : Request) (required : List Key) (earliest : Option Nat)
    (xs : List Appearance) :=
  required.all fun id => xs.any (fun x => selected v f x && x.exhibit==id && sound earliest x)

theorem signs (v f required earliest xs) : test v f required earliest xs=true ↔
    ∀ k ∈ required, ∃ x ∈ xs, selected v f x=true ∧ x.exhibit=k ∧ x.form=true ∧
      x.contents=true ∧ x.particulars=true ∧ (∀ d, earliest=some d → d≤x.dated) := by
  cases earliest <;> simp [test,List.all_eq_true,List.any_eq_true,sound,Option.all,and_assoc]
theorem appearance (date a fact) :
    sound date {a with actual:=fact}=sound date a := rfl

structure Inquiry where
  base : Undertaking
  terms : Rule
  linked : Key
  payable : Nat
  stamps : List Appearance
  exhibits : List Key
  since : Option Nat
  limit : Nat
  filed : Time
def point (t : Time) : Moment := ⟨t.day,t.withinDay⟩
def arrived (f : Request) : Option Time :=
  match f.main.delivery with
  | .received t => some t
  | _ => none

def submitted (g : Undertaking) (p : Rule) (f : Request) (t : Time) :=
  f.additions.isEmpty && f.main.inventoryKnown &&
    p.channels.all (fun xs => decide (f.main.channel ∈ xs)) &&
    g.issued.through (point f.main.sent) &&
    (arrived f).any (fun u => (point f.main.sent).through (point u) &&
      decide (t=chosen p f.main.sent u)) && p.withinDeadline g.last t
theorem submitted_iff (g p f t) : submitted g p f t=true ↔
    f.additions=[] ∧ f.main.inventoryKnown=true ∧
    (∀ xs, p.channels=some xs → f.main.channel ∈ xs) ∧
    g.issued.through (point f.main.sent)=true ∧
    (∃ u, arrived f=some u ∧ (point f.main.sent).through (point u)=true ∧
      t=chosen p f.main.sent u) ∧ By p g.last t := by
  have empty : f.additions.isEmpty=true ↔ f.additions=[] := by cases f.additions <;> simp [List.isEmpty]
  cases r : p.channels <;> cases a : arrived f <;>
    simp [submitted,empty,r,a,Option.any,Option.all,by_iff,and_assoc]

def lastDate (x : Inquiry) (f : Request) : Source → Nat
  | .demand => f.main.sent.day
  | .issued => x.base.issued.day



def uniquePaper (x : Inquiry) (f : Request) (v : Source) (k : Key) :=
  decide ((f.main.annexes.filter (fun a => a.kind==k)).length=1) &&
    decide ((x.stamps.filter (fun a => selected v f a && a.exhibit==k)).length=1) &&
    x.stamps.all (fun a => !(selected v f a && a.exhibit==k) ||
      decide (a.dated≤lastDate x f v))
def complete (x : Inquiry) (f : Request) (v : Source) :=
  EventKeys.distinct x.exhibits && EventKeys.distinct (x.terms.required.map (·.kind)) &&
  x.terms.required.all (fun r => decide (r.kind ∈ x.exhibits)) &&
    x.exhibits.all (fun k => x.terms.required.any (fun r => r.kind==k) &&
      uniquePaper x f v k)

def CompleteInventory (x : Inquiry) (f : Request) (v : Source) :=
  EventKeys.Unique x.exhibits ∧ EventKeys.Unique (x.terms.required.map (·.kind)) ∧
  (∀ r ∈ x.terms.required, r.kind ∈ x.exhibits) ∧
  ∀ k ∈ x.exhibits, (∃ r ∈ x.terms.required, r.kind=k) ∧
    (f.main.annexes.filter (fun a => a.kind==k)).length=1 ∧
    (x.stamps.filter (fun a => selected v f a && a.exhibit==k)).length=1 ∧
    ∀ a ∈ x.stamps, selected v f a=true → a.exhibit=k → a.dated≤lastDate x f v

theorem inventory_iff (x f v) : complete x f v=true ↔ CompleteInventory x f v := by
  have h (q r : Bool) : (!q || r)=true ↔ (q=true → r=true) := by cases q <;> simp
  simp only [complete,CompleteInventory,EventKeys.distinct_iff,uniquePaper,List.all_eq_true,List.any_eq_true,h,
    Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_imp,and_assoc]

def cleared (x : Inquiry) (f : Request) (v : Source) :=
  paperwork x.base x.terms f && x.linked==x.base.secured && f.subject==x.base.object &&
    decide (0 < f.requested) && decide (f.requested ≤ x.payable) &&
    x.limit == x.base.last && submitted x.base x.terms f x.filed &&
    Settlement.resolve silent x.filed.day x.base.quantity == some x.payable &&
    complete x f v && test v f x.exhibits x.since x.stamps

theorem check_iff (x f v) : cleared x f v=true ↔
    paperwork x.base x.terms f=true ∧ x.linked=x.base.secured ∧ f.subject=x.base.object ∧
    0<f.requested ∧ f.requested≤x.payable ∧ x.limit=x.base.last ∧
    submitted x.base x.terms f x.filed=true ∧ Settlement.Calculates silent x.filed.day x.base.quantity x.payable ∧
    CompleteInventory x f v ∧ test v f x.exhibits x.since x.stamps=true := by
  simp [cleared,Settlement.calculates,inventory_iff,and_assoc]
def old : Appearance := ⟨7,8,5,false,true,true,true,true,0,none,0⟩
def caseFile : Inquiry := ⟨{bank with last:=10},prescribed,11,100,[old],[7],none,10,⟨9,1⟩⟩
theorem old_act :
    cleared caseFile amended .demand=true ∧ cleared caseFile amended .issued=false ∧
    cleared {caseFile with stamps:=[{old with issuedWith:=true}]} amended .issued=true ∧
    cleared {caseFile with stamps:=[{old with actual:=some false}]} amended .demand=true ∧
    cleared {caseFile with stamps:=[{old with particulars:=false}]} amended .demand=false ∧
    cleared {caseFile with stamps:=[{old with contents:=false}]} amended .demand=false ∧
    cleared {caseFile with stamps:=[{old with form:=false}]} amended .demand=false ∧
    cleared {caseFile with since:=some 1} amended .demand=false ∧
    cleared {caseFile with linked:=12} amended .demand=false ∧
    cleared {caseFile with filed:=⟨11,1⟩} amended .demand=false ∧
    cleared caseFile {amended with requested:=101} .demand=false := by
  repeat' first | apply And.intro | rfl
theorem compared :
    let r := {prescribed with deadline:=.receipt}
    let late := {caseFile with terms:=r}
    cleared late amended .demand=false ∧ cleared {late with filed:=⟨11,1⟩} amended .demand=false ∧
    cleared {late with filed:=⟨11,1⟩,limit:=12} amended .demand=false ∧
    cleared {late with filed:=⟨11,1⟩,limit:=11,base:={bank with last:=11}} amended .demand=true ∧
    cleared {caseFile with payable:=101} {amended with requested:=101} .demand=false ∧
    cleared {caseFile with terms:={prescribed with channels:=some []}} amended .demand=false ∧
    cleared caseFile {amended with main:={amended.main with delivery:=.received ⟨9,0⟩}} .demand=false ∧
    cleared caseFile {amended with main:={amended.main with inventoryKnown:=false}} .demand=false ∧
    cleared {caseFile with base:={caseFile.base with issued:=⟨9,2⟩}} amended .demand=false := by
  repeat' first | apply And.intro | rfl

theorem identified :
    let seen := fun as_ ids => cleared {caseFile with stamps:=as_,exhibits:=ids} amended .demand
    seen [old] [7]=true ∧ seen [{old with exhibit:=999}] [999]=false ∧
    seen [{old with form:=false}] []=false ∧
    seen [{old with dated:=9}] [7]=true ∧ seen [{old with dated:=10}] [7]=false ∧
    seen [{old with dated:=99}] [7]=false ∧
    seen [old,{old with form:=false}] [7]=false ∧
    cleared caseFile {amended with main:={amended.main with annexes:=[act,act,explanation]}} .demand=false ∧
    cleared {caseFile with stamps:=[{old with issuedWith:=true,dated:=2}]} amended .issued=false := by
  repeat' first | apply And.intro | rfl

theorem repeatKind :
    cleared {caseFile with exhibits:=[7,7]} amended .demand = false ∧
    cleared {caseFile with terms:={prescribed with required:=prescribed.required ++ prescribed.required}}
      amended .demand = false ∧
    cleared caseFile {amended with main:={sheet with annexes:=[act,act,explanation]}}
      .demand = false ∧
    cleared caseFile amended .demand = true := by
  repeat' first | apply And.intro | rfl

end Dogma.Guarantee.Review

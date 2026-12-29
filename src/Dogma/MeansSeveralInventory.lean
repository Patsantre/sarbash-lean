import Dogma.SecondDemand
set_option autoImplicit false




namespace Dogma.Secondary.Means.Instant.Several
open Offset

inductive Way where
  | net (facts : Facts)
  | bank (data : Bank)
  deriving DecidableEq, Repr



structure Entry where
  title : String
  way : Way
  deriving DecidableEq, Repr



structure Pool where
  fund : String
  budget : Nat
  rows : List Entry
  deriving DecidableEq, Repr



structure Filing where
  title : String
  event : Register.Event
  paper : Option (Item Statement)
  deriving DecidableEq, Repr

structure Inventory where
  relation : Relation
  principal : Claim
  born : Moment
  history : History
  demand : Presentation.Demand
  filings : List Filing
  pools : List Pool

  exhaustive : Evidence

  identified : Evidence


  compatible : Evidence
  deriving DecidableEq, Repr

structure File where
  docket : Docket
  demand : Presentation.Demand
  extra : List Way
  inventory : Inventory
  law : Rule := {}

def File.time (f : File) := f.demand.time
def File.main (f : File) := f.docket.facts.principal
def File.roster (f : File) : List Way :=
  .net f.docket.facts :: .bank f.docket.bank :: f.extra

def Inventory.posted (i : Inventory) := i.filings.map Filing.event
def Inventory.rows (i : Inventory) := i.pools.bind Pool.rows
def Inventory.ways (i : Inventory) := i.rows.map Entry.way


def fixed (e : Evidence) := e == .yes || e == .no

def version (d : Facts) : World :=
  ⟨true,d.otherRight == .yes,d.ban.law == .yes,d.ban.contract == .yes⟩

theorem fixed_iff (e : Evidence) :
    fixed e=true ↔ e.allows (e == .yes)=true ∧ e.allows (!(e == .yes))=false := by
  cases e <;> decide

def File.choice (f : File) : Choice :=
  ⟨version f.docket.facts, f.docket.bank.order.permit == .yes⟩





def extend (p : Rule) (papers : Papers) (base : Register.Registry) :
    List Way → Register.Registry
  | [] => base
  | .bank _ :: rest => extend p papers base rest
  | .net d :: rest =>
    let r := extend p papers base rest
    let k := d.opposite.b.key
    {r with
      rights := fun j => if j=k then some d.opposite else r.rights j
      born := fun j => if j=k then some d.otherBirth else r.born j
      acts := fun j => match papers j with
        | some x => if x.what.passive=k then some (actual p d (version d) x) else r.acts j
        | none => none}

def File.book (f : File) :=
  let a := f.docket
  extend f.law a.papers (registry f.law a.facts f.choice.path a.papers) f.extra

def File.ledger (f : File) :=
  Register.report f.book (policy f.law) f.docket.entries f.time

theorem singleBook (f : File) (h : f.extra=[]) :
    f.ledger=Quota.account .perNotice f.law f.docket f.time f.choice.path := by
  rw [Quota.asBefore]
  simp only [File.ledger,File.book,h,extend,journal]

def onFile (f : File) : Way → Bool
  | .net d =>
    d.principal == f.main && d.birth == f.docket.facts.birth && d.right == .yes &&
    d.opposite.b.key != f.main.b.key && reciprocal f.main.b d.opposite.b &&
    Register.recorded f.book d.opposite d.otherBirth &&
    fixed d.otherRight && fixed d.ban.law && fixed d.ban.contract
  | .bank b => currentBank b f.time && correct f.main.b b && fixed b.order.permit

def Filed (f : File) : Way → Prop
  | .net d =>
    d.principal=f.main ∧ d.birth=f.docket.facts.birth ∧ d.right=.yes ∧
    d.opposite.b.key≠f.main.b.key ∧ f.main.b.debtor=d.opposite.b.creditor ∧
    f.main.b.creditor=d.opposite.b.debtor ∧ Register.Recorded f.book d.opposite d.otherBirth ∧
    fixed d.otherRight=true ∧ fixed d.ban.law=true ∧ fixed d.ban.contract=true
  | .bank b => DueFrom f.main.b b f.time ∧ fixed b.order.permit=true

theorem onFile_iff (f : File) (w : Way) : onFile f w=true ↔ Filed f w := by
  cases w <;> simp [onFile,Filed,reciprocal,Register.recorded_iff,←bank_iff,and_assoc]

theorem consistent (f : File) (d : Facts) (h : Filed f (.net d)) : Fits d (version d) := by
  obtain ⟨_,_,a,_,_,_,_,x,y,z⟩ := h
  exact ⟨by simp [version,a,Evidence.allows],((fixed_iff _).mp x).1,
    ((fixed_iff _).mp y).1,((fixed_iff _).mp z).1⟩




def root (d : Facts) := {d.opposite.b with key:=0, units:=0}

def apart : Way → Way → Bool
  | .net d, .net e => d.opposite.b.key != e.opposite.b.key && root d != root e
  | .bank b, .bank c => b.order.account != c.order.account
  | _, _ => true

section
variable {α : Type}

def checkPairs (p : α → α → Bool) : List α → Bool
  | [] => true
  | x::xs => xs.all (p x) && checkPairs p xs

def Pairwise (p : α → α → Bool) : List α → Prop
  | [] => True
  | x::xs => (∀ y ∈ xs, p x y=true) ∧ Pairwise p xs

theorem pairs_iff (p : α → α → Bool) (xs : List α) :
    checkPairs p xs=true ↔ Pairwise p xs := by
  induction xs <;> simp_all [checkPairs,Pairwise,List.all_eq_true]

theorem conflict (p : α → α → Bool) (front : List α) (x : α) (tail : List α)
    (y : α) (mem : y ∈ tail) (bad : p x y=false) :
    ¬ Pairwise p (front ++ x::tail) := by
  induction front with
  | nil =>
    intro h
    have e := h.1 y mem
    rw [bad] at e
    cases e
  | cons _ _ ih => exact fun h => ih h.2
end

def titles (a b : Entry) := a.title != b.title
def resources (a b : Pool) := a.fund != b.fund

def checkRoster (f : File) :=
  let i := f.inventory
  checkPairs apart f.roster && checkPairs apart i.ways &&
  checkPairs titles i.rows && checkPairs resources i.pools &&
  i.pools.all (fun g => g.fund != "" && !g.rows.isEmpty) &&
  i.rows.all (fun r => r.title != "") &&
  f.roster.all (fun w => decide (w ∈ i.ways)) &&
  i.ways.all (fun w => decide (w ∈ f.roster)) &&
  f.roster.all (onFile f)

structure Roster (f : File) : Prop where
  submitted : Pairwise apart f.roster
  listed : Pairwise apart f.inventory.ways
  labels : Pairwise titles f.inventory.rows
  funds : Pairwise resources f.inventory.pools
  populated : ∀ g ∈ f.inventory.pools, g.fund≠"" ∧ g.rows.isEmpty=false
  named : ∀ r ∈ f.inventory.rows, r.title≠""
  included : ∀ w ∈ f.roster, w ∈ f.inventory.ways
  complete : ∀ w ∈ f.inventory.ways, w ∈ f.roster
  filed : ∀ w ∈ f.roster, Filed f w

theorem roster_iff (f : File) : checkRoster f=true ↔ Roster f := by
  simp only [checkRoster,Bool.and_eq_true,pairs_iff,List.all_eq_true,bne_iff_ne,
    Bool.not_eq_true',decide_eq_true_eq,onFile_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,h⟩,i⟩,j⟩
    exact ⟨a,b,c,d,e,g,h,i,j⟩
  · rintro ⟨a,b,c,d,e,g,h,i,j⟩
    exact ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,g⟩,h⟩,i⟩,j⟩

theorem everyEntry (f : File) (h : Roster f) (g : Pool) (m : g ∈ f.inventory.pools)
    (e : Entry) (n : e ∈ g.rows) : Filed f e.way := by
  exact h.filed _ (h.complete _ (List.mem_map.mpr ⟨e,Joint.collect.mpr ⟨g,m,n⟩,rfl⟩))

theorem known (f : File) (h : Roster f) : Known f.docket f.choice := by
  have net := h.filed (.net f.docket.facts) (by simp [File.roster])
  have bank := h.filed (.bank f.docket.bank) (by simp [File.roster])
  exact ⟨consistent _ _ net,((fixed_iff _).mp bank.2).1⟩




def documented (f : File) (r : Filing) :=
  r.title != "" && match r.event.what with
  | .payment m => r.paper.isNone && (m.forKey == f.main.b.key ||
      f.roster.any fun w => match w with
      | .net d => m.forKey == d.opposite.b.key && d.otherRight == .yes
      | .bank _ => false)
  | .delivery id _ => r.paper.any fun x =>
      x.uid == id && f.docket.papers id == some x && x.what.active == f.main.b.key &&
      f.roster.any fun w => match w with
      | .net d => x.what.passive == d.opposite.b.key && x.deal == d.opposite.b.deal &&
          f.book.acts id == some (actual f.law d (version d) x)
      | .bank _ => false

def actsApart (r u : Filing) :=
  match r.paper, u.paper with
  | some x, some y =>
    if x.uid=y.uid then r.title == u.title && x == y
    else r.title != u.title && {x with uid:=y.uid} != y
  | _, _ => r.title != u.title

def check (f : File) :=
  let i := f.inventory
  let a := f.docket
  i.exhaustive == .yes && i.identified == .yes && i.compatible == .yes &&
  i.relation == a.relation && i.principal == f.main && i.born == a.facts.birth &&
  i.history == visibleHistory a.history f.time && i.demand == f.demand &&
  i.posted == Register.through a.entries f.time &&
  i.filings.all (documented f) && checkPairs actsApart i.filings &&
  Presentation.good a f.demand && Register.recorded f.book f.main a.facts.birth &&
  checkRoster f

structure Verified (f : File) : Prop where
  full : f.inventory.exhaustive=.yes
  identity : f.inventory.identified=.yes
  joint : f.inventory.compatible=.yes
  relation : f.inventory.relation=f.docket.relation
  principal : f.inventory.principal=f.main
  birth : f.inventory.born=f.docket.facts.birth
  first : f.inventory.history=visibleHistory f.docket.history f.time
  second : f.inventory.demand=f.demand
  postings : f.inventory.posted=Register.through f.docket.entries f.time
  papers : ∀ r ∈ f.inventory.filings, documented f r=true
  distinct : Pairwise actsApart f.inventory.filings
  link : Presentation.Linked f.docket f.demand
  recorded : Register.Recorded f.book f.main f.docket.facts.birth
  roster : Roster f

theorem check_iff (f : File) : check f=true ↔ Verified f := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Presentation.good_iff,
    Register.recorded_iff,roster_iff,List.all_eq_true,pairs_iff,and_assoc]
  constructor
  · rintro ⟨a,b,c,d,e,g,h,i,j,k,l,m,p,q⟩
    exact ⟨a,b,c,d,e,g,h,i,j,k,l,m,p,q⟩
  · rintro ⟨a,b,c,d,e,g,h,i,j,k,l,m,p,q⟩
    exact ⟨a,b,c,d,e,g,h,i,j,k,l,m,p,q⟩

theorem paperIdentity (f : File) (h : Verified f) (r : Filing) (m : r ∈ f.inventory.filings)
    (id who : Key) (k : r.event.what=.delivery id who) :
    ∃ x, r.paper=some x ∧ x.uid=id ∧ f.docket.papers id=some x ∧
      x.what.active=f.main.b.key ∧ ∃ d, Way.net d ∈ f.roster ∧
        x.what.passive=d.opposite.b.key ∧ x.deal=d.opposite.b.deal ∧
        f.book.acts id=some (actual f.law d (version d) x) := by
  have q := h.papers r m
  cases eq : r.paper with
  | none => simp [documented,k,eq,Option.any] at q
  | some x =>
    simp [documented,k,eq,Option.any,List.any_eq_true,and_assoc] at q
    obtain ⟨_,p,g,y,w,i,j⟩ := q
    cases w with
    | bank => cases j
    | net d => exact ⟨x,rfl,p,g,y,d,i,by simpa [and_assoc] using j⟩



theorem identity (f : File) (h : Verified f) (n : Nat) (r : HearingAt f.docket f.time n) :
    f.inventory.principal.b=f.inventory.relation.debt ∧
    f.inventory.history.request=f.docket.history.request ∧
    f.inventory.demand.what.principalCall=f.inventory.history.request.uid ∧
    f.inventory.demand.what.against=f.inventory.relation.additional ∧
    f.inventory.demand.what.debt=f.inventory.principal.b.key := by
  obtain ⟨_,_,same,_⟩ := r
  obtain ⟨_,_,person,debt,first,_⟩ := h.link
  rw [h.relation,h.principal,h.first,h.second]
  exact ⟨same,rfl,first,person,debt.trans (congrArg Bond.key same.symm)⟩



theorem noOmission (f : File) (h : Verified f) (w : Way) :
    w ∈ f.roster ↔ ∃ g ∈ f.inventory.pools, ∃ e ∈ g.rows, e.way=w := by
  have eq : w ∈ f.roster ↔ w ∈ f.inventory.ways :=
    ⟨h.roster.included w,h.roster.complete w⟩
  rw [eq,Inventory.ways,List.mem_map]
  constructor
  · rintro ⟨e,k,rfl⟩
    obtain ⟨g,m,n⟩ := Joint.collect.mp k
    exact ⟨g,m,e,n,rfl⟩
  · rintro ⟨g,m,e,n,rfl⟩
    exact ⟨e,Joint.collect.mpr ⟨g,m,n⟩,rfl⟩

theorem noDoubleFund (f : File) (h : Verified f) (xs ys : List Pool) (g b : Pool)
    (seq : f.inventory.pools=xs ++ g::ys) (m : b ∈ ys) : g.fund≠b.fund := by
  intro e
  have k := h.roster.funds
  rw [seq] at k
  exact conflict resources xs g ys b m (by simp [resources,e]) k

theorem noAlias (f : File) (h : Verified f) (xs ys : List Entry) (a b : Entry)
    (seq : f.inventory.rows=xs ++ a::ys) (m : b ∈ ys) : a.title≠b.title := by
  intro e
  have k := h.roster.labels
  rw [seq] at k
  exact conflict titles xs a ys b m (by simp [titles,e]) k

theorem noDuplicate (f : File) (h : Verified f) (xs ys : List Way) (a b : Way)
    (seq : f.inventory.ways=xs ++ a::ys) (m : b ∈ ys) : apart a b=true := by
  have k := h.roster.listed
  rw [seq] at k
  cases e : apart a b with
  | true => rfl
  | false => exact (conflict apart xs a ys b m e k).elim

def Posted (f : File) (s : Register.Ledger) :=
  Trace.Admissible f.inventory.posted ∧
  Register.Sequence f.book (policy f.law) {} f.inventory.posted s

theorem ledger_iff (f : File) (h : Verified f) (s : Register.Ledger) :
    f.ledger=some s ↔ Posted f s := by
  rw [Posted,h.postings,File.ledger,Register.report_iff]

theorem conservation (f : File) (h : Verified f) (s : Register.Ledger) (j : Posted f s) :
    Register.room s f.main + Register.used s f.main.b.key = f.main.b.units ∧
    ∀ d, Way.net d ∈ f.roster →
      Register.room s d.opposite + Register.used s d.opposite.b.key = d.opposite.b.units := by
  have safe := (Register.allSteps j.2 (fun _ _ _ => Nat.zero_le _) 0).1
  refine ⟨Nat.sub_add_cancel (safe _ _ h.recorded.1),?_⟩
  intro d m
  obtain ⟨_,_,_,_,_,_,q,_⟩ := h.roster.filed _ m
  exact Nat.sub_add_cancel (safe _ _ q.1)

end Dogma.Secondary.Means.Instant.Several

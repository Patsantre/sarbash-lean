import Dogma.EndAgreement




set_option autoImplicit false
namespace Dogma.EndScope.Identification

structure Term where
  p : Person
  q : Person
  byP : Bool
  byQ : Bool
  lawful : Evidence
  circumstance : Key
  ending : Option (Bond × Segment)
  deriving Repr, DecidableEq
structure Occurrence where
  term : Key
  circumstance : Key
  established : Evidence
  deriving Repr, DecidableEq
abbrev Deed := Item Term
abbrev Entry := Item Occurrence

def contractEnds (d : Deed) (e : Entry) (t : Moment) :=
  d.uid != e.uid && d.deal==e.deal && d.uid==e.what.term &&
    d.what.p != d.what.q && d.what.byP && d.what.byQ && d.what.lawful==.yes &&
    d.what.circumstance==e.what.circumstance && e.what.established==.yes &&
    d.time.through e.time && e.time.through t

def Established (d : Deed) (e : Entry) (t : Moment) :=
  d.uid≠e.uid ∧ d.deal=e.deal ∧ d.uid=e.what.term ∧
    d.what.p≠d.what.q ∧ d.what.byP=true ∧ d.what.byQ=true ∧ d.what.lawful=.yes ∧
    d.what.circumstance=e.what.circumstance ∧ e.what.established=.yes ∧
    d.time.through e.time=true ∧ e.time.through t=true

theorem ending (d e t) : contractEnds d e t=true ↔ Established d e t := by
  simp [contractEnds,Established,and_assoc]

def onEvent (a : Obligation) (e : Entry) : Event :=
  ⟨a.bond.key,.objective,e.time,0,false,false,true⟩
def names (d : Deed) (u : Part) :=
  d.deal==u.debt.bond.deal && parties ⟨d.what.p,d.what.q,d.what.byP,d.what.byQ,d.time,[]⟩ u &&
    d.what.ending==some (u.debt.bond,u.units) && free u.restrictions

def Named (d : Deed) (u : Part) :=
  let b := u.debt.bond
  d.deal=b.deal ∧ d.what.p≠d.what.q ∧
    ((b.debtor=d.what.p ∧ b.creditor=d.what.q) ∨ (b.debtor=d.what.q ∧ b.creditor=d.what.p)) ∧
    d.what.ending=some (b,u.units) ∧ u.restrictions.law=false ∧ u.restrictions.nature=false

theorem naming (d u) : names d u=true ↔ Named d u := by
  simp [names,Named,parties,free,and_assoc]

def basis (a : Obligation) := authority a .objective .agreement

def remains (v : View) (d : Deed) (e : Entry) (t : Moment) (u : Part) :=
  if contractEnds d e t && names d u then
    finish v .express u.debt [basis u.debt] (onEvent u.debt e) u.units t
  else none

theorem exactly (v d e t u n) : remains v d e t u=some n ↔
    Established d e t ∧ Named d u ∧ Portion v u.debt u.units ∧
    u.units.low<u.units.high ∧ n+(u.units.high-u.units.low)=u.debt.bond.units := by
  unfold remains
  by_cases g : contractEnds d e t && names d u
  · rw [if_pos g,finish_iff]
    rw [Bool.and_eq_true,ending,naming] at g
    have h := g.1.2.2.2.2.2.2.2.2.2.2
    simp [g.1,g.2,Terminated,Occurred,onEvent,h,basis,authority,Linked,and_assoc]
  rw [if_neg g]
  rw [Bool.and_eq_true,ending,naming] at g
  exact iff_of_false (by simp) (fun h => g ⟨h.1,h.2.1⟩)

theorem same (v w d e t s u y n k)
    (a : remains v d e t u=some n) (b : remains w d e s y=some k) :
    u.debt.bond=y.debt.bond ∧ u.units=y.units ∧ n=k := by
  obtain ⟨_,_,_,h,_,_⟩ := (exactly ..).mp a |>.2.1
  obtain ⟨_,_,_,j,_,_⟩ := (exactly ..).mp b |>.2.1
  obtain ⟨r,q⟩ := Prod.mk.inj (Option.some.inj (h.symm.trans j))
  have l := ((exactly ..).mp a).2.2.2.2
  have m := ((exactly ..).mp b).2.2.2.2
  rw [q,r] at l
  exact ⟨r,q,by omega⟩

namespace Trials
def three := contract 7 3 true
def one : Part := ⟨three,⟨0,1⟩,clear⟩
def provision : Deed := ⟨51,7,⟨1,2⟩,⟨10,20,true,true,.yes,77,some (three.bond,one.units)⟩⟩
def observed : Entry := ⟨52,7,⟨2,1⟩,⟨51,77,.yes⟩⟩
def onlyContract := {provision with what:={provision.what with ending:=none}}
def query (p : Part) (d := provision) (e := observed) (cut := Moment.mk 2 1) :=
  remains .act d e cut p
def check (b : Bond) := query {one with debt:={three with bond:=b}}

theorem separate :
    contractEnds onlyContract observed ⟨2,1⟩=true ∧ query one onlyContract=none ∧
    query one=some 2 ∧ query {one with units:=⟨1,2⟩}=none ∧
    query {one with units:=whole three}=none ∧
    check {three.bond with deal:=99}=none ∧ check {three.bond with creditor:=80}=none ∧
    check {three.bond with source:=30}=none ∧ check {three.bond with basis:=.injury}=none ∧
    check {three.bond with units:=4}=none ∧
    query one provision {observed with uid:=51}=none ∧
    query one provision {observed with deal:=99}=none ∧
    query one provision {observed with what:={observed.what with circumstance:=78}}=none ∧
    query one provision observed ⟨2,0⟩=none ∧
    query one {provision with what:={provision.what with lawful:=.unknown}}=none ∧
    query {one with restrictions:=⟨false,true⟩}=none ∧
    query {one with debt:={three with goal:=.achieved}}=some 2 := by decide
end Trials
end Dogma.EndScope.Identification

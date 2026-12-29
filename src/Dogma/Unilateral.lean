import Dogma.GoodFaith
import Dogma.Performance



set_option autoImplicit false
namespace Dogma.Unilateral

inductive Act where | leave | alter
  deriving DecidableEq, Repr
inductive Ground where | code | statute | regulation | agreement
  deriving DecidableEq, Repr

inductive Reading where
  | notAll | mixedOnly | status
  deriving DecidableEq, Repr

structure Party where
  id : Person
  registered : Bool
  commercialHere : Bool
  deriving DecidableEq, Repr

def asBusiness (v : Reading) (p : Party) :=
  if v == .status then p.registered else p.commercialHere

structure Relation where
  deal : Deal
  first : Party
  second : Party
  deriving DecidableEq, Repr

structure Rule where
  deal : Deal
  side : Person
  kind : Act
  ground : Ground
  deriving DecidableEq, Repr

structure Question where
  c : Relation
  act : Act
  lawsAndTerms : List Rule
  special : List Rule


  prior : Bool
  deriving DecidableEq, Repr

def matchesParty (q : Question) (r : Rule) :=
  q.c.first.id == r.side && q.c.deal == r.deal && q.act == r.kind && q.c.first.id != q.c.second.id

def Applies (q : Question) (r : Rule) :=
  q.c.first.id = r.side ∧ q.c.deal = r.deal ∧ q.act = r.kind ∧ q.c.first.id ≠ q.c.second.id

theorem applies_iff (q : Question) (r : Rule) :
    matchesParty q r = true ↔ Applies q r := by
  simp [matchesParty,Applies,and_assoc]

def enabled (q : Question) :=
  q.special.any (fun r => matchesParty q r && r.ground != .agreement)

def unconstrained (v : Reading) (q : Question) :=
  asBusiness v q.c.second || enabled q ||
    (!asBusiness v q.c.first && v != .mixedOnly)

def CanAgree (v : Reading) (q : Question) :=
  (asBusiness v q.c.first = true ∧ asBusiness v q.c.second = true) ∨
  (asBusiness v q.c.first = false ∧ (asBusiness v q.c.second = true ∨ v ≠ .mixedOnly)) ∨
  ∃ r ∈ q.special, Applies q r ∧ r.ground ≠ .agreement

theorem freedom_iff (v : Reading) (q : Question) :
    unconstrained v q = true ↔ CanAgree v q := by
  simp only [unconstrained,enabled,CanAgree,List.any_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    applies_iff,bne_iff_ne,Bool.not_eq_true]
  cases asBusiness v q.c.first <;> cases asBusiness v q.c.second <;>
    simp [or_assoc,or_comm,or_left_comm]

def grounds (v : Reading) (q : Question) :=
  (q.lawsAndTerms.filter (fun r => matchesParty q r &&
    (r.ground != .agreement || unconstrained v q))).map (·.ground)

def Power (v : Reading) (q : Question) (g : Ground) :=
  ∃ r ∈ q.lawsAndTerms, Applies q r ∧ r.ground = g ∧
    (g ≠ .agreement ∨ CanAgree v q)

theorem grounds_iff (v : Reading) (q : Question) (g : Ground) :
    g ∈ grounds v q ↔ Power v q g := by
  simp only [grounds,Power,List.mem_map,List.mem_filter,Bool.and_eq_true,
    Bool.or_eq_true,applies_iff,freedom_iff,bne_iff_ne]
  exact ⟨fun ⟨r,⟨a,b,c⟩,h⟩ => ⟨r,a,b,h,h ▸ c⟩,
    fun ⟨r,a,b,h,c⟩ => ⟨r,⟨a,b,h.symm ▸ c⟩,h⟩⟩

def has (v : Reading) (q : Question) := !(grounds v q).isEmpty

theorem power_iff (v : Reading) (q : Question) :
    has v q = true ↔ ∃ g, Power v q g := by
  simp only [has,← grounds_iff]
  cases grounds v q with
  | nil => simp [List.isEmpty]
  | cons a ys =>
    have h : ∃ g, g ∈ a::ys := ⟨a,List.mem_cons_self _ _⟩
    rw [iff_true_intro h]; simp [List.isEmpty]

structure Notice where
  fromParty : Person
  toParty : Person
  requested : Act
  deriving DecidableEq, Repr



def matures (rec : Moment) (lag : Nat) : Moment :=
  if lag = 0 then rec else ⟨rec.day+lag,0⟩

def required (q : Question) : Notice := ⟨q.c.first.id,q.c.second.id,q.act⟩

def exercise (v : Reading) (q : Question) (ns : List (Item Notice))
    (lag : Nat) (reasonable : Bool) (atTime : Moment) :=
  has v q && reasonable && ns.any (fun e => e.deal == q.c.deal &&
    e.what == required q && (!q.prior || e.time.earlier atTime) &&
    (matures e.time lag).through atTime)

theorem exercise_iff (v : Reading) (q : Question) (ns : List (Item Notice))
    (lag : Nat) (reasonable : Bool) (atTime : Moment) :
    exercise v q ns lag reasonable atTime = true ↔
    (∃ g, Power v q g) ∧ reasonable = true ∧
    ∃ e ∈ ns, e.deal = q.c.deal ∧ e.what = required q ∧
      (q.prior=false ∨ e.time.earlier atTime=true) ∧ (matures e.time lag).through atTime = true := by
  simp [exercise,power_iff,List.any_eq_true,and_assoc]

def raiseRent (v : Reading) (q : Question) (authorized : Faith.Authority)
    (amount : Nat) (disproportion : Evidence) :=
  let audit := Faith.rent ⟨.author,false,false⟩ authorized amount disproportion
  (has v q && q.act == .alter && audit.formalPower,audit.adverse)

theorem price_iff (v : Reading) (q : Question) (authorized : Faith.Authority)
    (amount : Nat) (disproportion : Evidence) :
    (raiseRent v q authorized amount disproportion).1 = true ↔
      (∃ g, Power v q g) ∧ q.act = .alter ∧ Faith.within authorized amount = true := by
  simp [raiseRent,power_iff,Faith.rent,and_assoc]

def ordinary (a b : Bool) : Relation := ⟨7,⟨10,a,a⟩,⟨20,b,b⟩⟩
def rule (g : Ground) : Rule := ⟨7,10,.leave,g⟩
def contract (a b clause special : Bool) : Question :=
  ⟨ordinary a b,.leave,if clause then [rule .agreement] else [],
    (if special then [rule .regulation] else []),false⟩
def sent : Item Notice := ⟨9,7,⟨5,1⟩,⟨10,20,.leave⟩⟩
def lease := {contract true true true false with prior:=true}
def household := {lease with c:=⟨7,⟨10,true,true⟩,⟨20,true,false⟩⟩}
def variation : Question := ⟨ordinary true true,.alter,[⟨7,10,.alter,.agreement⟩],[],false⟩

theorem profiles :
    has .notAll (contract true false true false) = false ∧
    has .notAll (contract false true true false) = true ∧
    has .notAll (contract true false true true) = true ∧
    has .notAll (contract true false false true) = false ∧
    has .mixedOnly (contract false false true false) = false ∧
    has .notAll (contract false false true false) = true ∧
    has .notAll household = false ∧ has .status household = true ∧
    has .notAll {lease with act:=.alter} = false ∧
    has .notAll {lease with lawsAndTerms:=[⟨7,20,.leave,.statute⟩]} = false ∧
    grounds .notAll {lease with lawsAndTerms:=[rule .code,rule .agreement]} =
      [.code,.agreement] := by decide

theorem beforeNotice (v) (q : Question) (ns lag g t) (prior : q.prior=true)
    (h : exercise v q ns lag g t=true) :
    q.c.first.id ≠ q.c.second.id ∧ ∃ e ∈ ns, e.deal=q.c.deal ∧ e.what=required q ∧
      e.time.earlier t=true ∧ (matures e.time lag).through t=true := by
  obtain ⟨⟨_,_,_,a,_,_⟩,_,e,b,c,d,h',j⟩ := (exercise_iff ..).mp h
  exact ⟨a.2.2.2,e,b,c,d,h'.resolve_left (by simp [prior]),j⟩

theorem office :
    exercise .notAll lease [sent] 2 true ⟨6,8⟩ = false ∧
    exercise .notAll lease [sent] 2 true ⟨7,0⟩ = true ∧
    exercise .notAll lease [sent] 2 false ⟨7,0⟩ = false ∧
    exercise .notAll lease [{sent with deal:=8}] 2 true ⟨7,0⟩ = false ∧
    exercise .notAll lease [sent] 0 true ⟨5,0⟩ = false ∧
    exercise .notAll lease [sent] 0 true ⟨5,1⟩ = false ∧
    exercise .notAll lease [sent] 0 true ⟨5,2⟩ = true ∧
    exercise .notAll {lease with c:={lease.c with second:=lease.c.first}}
      [{sent with what:=⟨10,10,.leave⟩}] 2 true ⟨7,1⟩ = false ∧
    raiseRent .notAll variation .open 110 .no = (true,.no) ∧
    raiseRent .notAll variation .open 110 .yes = (true,.yes) ∧
    raiseRent .notAll variation (.band 50 100) 110 .no = (false,.no) := by decide
end Dogma.Unilateral

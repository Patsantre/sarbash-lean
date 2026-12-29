import Dogma.TimeRule



set_option autoImplicit false
namespace Dogma.DemandTime
open Timing

inductive Clock where | presentation | receipt
  deriving Repr, DecidableEq
inductive Source where | law | act | terms | habit | nature
  deriving Repr, DecidableEq

structure Terms where
  clause : Clause
  loan : Bool := false
  different : Option (Source × Nat) := none
  excludeInitiative : Option Source := none
  deriving Repr, DecidableEq



def applicable (t : Terms) :=
  if t.loan then
    match t.different with
    | some (.terms,n) => some (Source.terms,n)
    | _ => none
  else t.different

def clock (v : Clock) (t : Terms) :=
  if t.loan && (applicable t).isNone then Clock.presentation else v
def grace (t : Terms) :=
  match applicable t with
  | some (_,n) => n
  | none => if t.loan then 30 else 7

theorem grace_iff (t : Terms) (d : Nat) :
    grace t = d ↔ (∃ s, applicable t = some (s,d)) ∨
      (applicable t = none ∧ ((t.loan = true ∧ d = 30) ∨ (t.loan = false ∧ d = 7))) := by
  cases h : applicable t with
  | none => cases k : t.loan <;> simp [grace,h,k] <;> exact eq_comm
  | some p => cases p; simp [grace,h]

theorem special (t : Terms) (v : Clock) (a : t.loan=true)
    (no : ∀ n, t.different ≠ some (.terms,n)) :
    grace t=30 ∧ clock v t=.presentation := by
  have h : applicable t = none := by
    cases g : t.different with
    | none => simp [applicable,a,g]
    | some p =>
      obtain ⟨s,n⟩ := p
      cases s <;> first | exact False.elim (no n g) | simp [applicable,a,g]
  simp [grace,clock,h,a]

structure Call where
  key : Key
  byWhom : Person
  toWhom : Person
  received : Option Moment
  deriving DecidableEq, Repr

def stamp (v : Clock) (x : Item Call) : Option Moment :=
  match v with
  | .presentation => some x.time
  | .receipt => x.what.received

def directed (b : Bond) (x : Item Call) :=
  x.deal == b.deal && x.what.key == b.key && x.what.byWhom == b.creditor &&
  x.what.toWhom == b.debtor && x.what.received.all (fun r => x.time.through r)

def Directed (b : Bond) (x : Item Call) :=
  x.deal = b.deal ∧ x.what.key = b.key ∧ x.what.byWhom = b.creditor ∧
  x.what.toWhom = b.debtor ∧ ∀ r, x.what.received = some r → x.time.through r = true

theorem directed_iff (b : Bond) (x : Item Call) :
    directed b x = true ↔ Directed b x := by
  cases h : x.what.received <;> simp [directed,Directed,h,Option.all,and_assoc]

def times (b : Bond) (v : Clock) (cut : Moment) (xs : List (Item Call)) :=
  (xs.filter (directed b)).bind fun x => (stamp v x).toList.filter (·.through cut)

def Started (b : Bond) (v : Clock) (cut : Moment) (xs : List (Item Call)) (m : Moment) :=
  ∃ x ∈ xs, Directed b x ∧ stamp v x = some m ∧ m.through cut = true

theorem times_iff (b : Bond) (v : Clock) (cut : Moment) (xs : List (Item Call)) (m : Moment) :
    m ∈ times b v cut xs ↔ Started b v cut xs m := by
  have aux (s : Option Moment) : m ∈ s.toList ↔ s = some m := by
    cases s <;> simp [Option.toList] <;> exact eq_comm
  simp only [times,Joint.collect,List.mem_filter,aux,directed_iff,Started,and_assoc]

def beginAt (b : Bond) (v : Clock) (t : Terms) (cut : Moment) (xs : List (Item Call)) :=
  let stamps := times b (clock v t) cut xs
  stamps.filter fun z => Trace.ordered xs && phase t.clause cut == .demand &&
    stamps.all (z.through ·)

def Begun (b : Bond) (v : Clock) (t : Terms) (cut : Moment) (xs : List (Item Call)) (m : Moment) :=
  Started b (clock v t) cut xs m ∧ Trace.Admissible xs ∧
    t.clause.fixed = none ∧ (t.clause.form = .unscheduled ∨ t.clause.form = .demand) ∧
    ∀ y, Started b (clock v t) cut xs y → m.through y = true

theorem begin_iff (b : Bond) (v : Clock) (t : Terms) (cut : Moment) (xs : List (Item Call)) (m : Moment) :
    m ∈ beginAt b v t cut xs ↔ Begun b v t cut xs m := by
  simp [beginAt,List.mem_filter,List.all_eq_true,times_iff,Trace.ordered_iff,Begun,and_assoc]
  simp only [Timing.demand_iff,and_assoc,iff_self,implies_true]

theorem unique {b : Bond} {v : Clock} {t : Terms} {cut : Moment} {xs : List (Item Call)}
    {m n : Moment} (a : m ∈ beginAt b v t cut xs) (c : n ∈ beginAt b v t cut xs) : m = n := by
  have ha := (begin_iff _ _ _ _ _ _).mp a
  have hc := (begin_iff _ _ _ _ _ _).mp c
  have i := (Moment.through_iff _ _).mp (ha.2.2.2.2 _ hc.1)
  have j := (Moment.through_iff _ _).mp (hc.2.2.2.2 _ ha.1)
  cases m; cases n; simp at *; omega



def firstStart (b : Bond) (v : Clock) (t : Terms) (cut : Moment) (xs : List (Item Call)) :=
  (beginAt b v t cut xs).take 1

theorem first_iff (b v t cut xs m) :
    m ∈ firstStart b v t cut xs ↔ Begun b v t cut xs m := by
  rw [← begin_iff]
  unfold firstStart
  cases h : beginAt b v t cut xs with
  | nil => simp
  | cons n ns =>
    have q : n ∈ beginAt b v t cut xs := by simp [h]
    constructor
    · intro k
      have : m=n := by simpa using k
      simp [this]
    · intro k
      have r := unique (b:=b) (v:=v) (t:=t) (cut:=cut) (xs:=xs) (m:=m) (by rw [h]; exact k) q
      simp [r]

def deadlines (b : Bond) (v : Clock) (t : Terms) (cut : Moment) (xs : List (Item Call)) :=
  (firstStart b v t cut xs).map fun m => m.day + grace t

theorem deadlines_iff (b : Bond) (v : Clock) (t : Terms) (cut : Moment) (xs : List (Item Call)) (d : Nat) :
    d ∈ deadlines b v t cut xs ↔ ∃ m, Begun b v t cut xs m ∧ m.day + grace t = d := by
  simp only [deadlines,List.mem_map,first_iff]

theorem atMostOne (b v t cut xs) : (deadlines b v t cut xs).length ≤ 1 := by
  unfold deadlines firstStart
  cases beginAt b v t cut xs <;> simp

inductive Silence where | still | withinReasonable
  deriving Repr, DecidableEq

def insist (s : Silence) (b : Bond) (v : Clock) (t : Terms) (cut limit : Moment)
    (xs : List (Item Call)) :=
  let byDate := if s == .still then cut else limit
  Trace.ordered xs && phase t.clause cut == .demand && t.excludeInitiative.isNone &&
    limit.earlier cut && (times b (clock v t) byDate xs).isEmpty

theorem insist_iff (s : Silence) (b : Bond) (v : Clock) (t : Terms) (cut limit : Moment)
    (xs : List (Item Call)) :
    insist s b v t cut limit xs = true ↔
      Trace.Admissible xs ∧ t.clause.fixed = none ∧
        (t.clause.form = .unscheduled ∨ t.clause.form = .demand) ∧
        t.excludeInitiative = none ∧ limit.earlier cut = true ∧
        ¬∃ m, Started b (clock v t) (if s = .still then cut else limit) xs m := by
  have em (ys : List Moment) : ys.isEmpty = true ↔ ¬∃ m, m ∈ ys := by
    cases ys with
    | nil => simp [List.isEmpty]
    | cons y ys =>
      exact ⟨(fun h => by cases h),fun f => False.elim (f ⟨y,List.mem_cons_self _ _⟩)⟩
  simp only [insist,em,← times_iff,Bool.and_eq_true,Trace.ordered_iff,beq_iff_eq,demand_iff]
  cases t.excludeInitiative <;> simp [Option.isNone,and_assoc]
  simp only [Timing.demand_iff,and_assoc,iff_self,implies_true]

theorem silence (b v t cut limit xs n)
    (h : n ∈ deadlines b v t cut xs) :
    insist .still b v t cut limit xs=false := by
  obtain ⟨m,k,_⟩ := (deadlines_iff ..).mp h
  rw [← Bool.not_eq_true,insist_iff]
  rintro ⟨_,_,_,_,_,no⟩
  exact no ⟨m,k.1⟩

def b : Bond := ⟨7,2,5,.agreement,10,20,.doAct,.money 1,100⟩
def blank : Terms := {clause:=⟨.contract,.unscheduled,none⟩}
def sent (i d : Nat) (toWhom : Person) (r : Option Nat) : Item Call :=
  ⟨i,2,⟨d,1⟩,⟨7,20,toWhom,r.map (fun n => ⟨n,2⟩)⟩⟩
def pair := [sent 1 1 10 (some 3)]
def legacy (cut msg : Nat) :=
  insist .still b .receipt blank ⟨cut,9⟩ ⟨4,9⟩ (if msg = 0 then [] else [sent 1 msg 10 (some msg)])

theorem loan :
    deadlines b .receipt {blank with loan:=true,different:=some (.habit,1)} ⟨9,9⟩ pair = [31] ∧
    deadlines b .receipt {blank with loan:=true,different:=some (.terms,1)} ⟨9,9⟩ pair = [4] ∧
    deadlines b .presentation {blank with different:=some (.habit,1)} ⟨9,9⟩ pair = [2] := by decide

theorem examples :
    deadlines b .presentation blank ⟨9,9⟩ pair = [8] ∧
    deadlines b .receipt blank ⟨9,9⟩ pair = [10] ∧
    deadlines b .receipt blank ⟨2,9⟩ pair = [] ∧
    deadlines b .receipt {blank with loan:=true} ⟨9,9⟩ pair = [31] ∧
    deadlines b .receipt {blank with loan:=true,different:=some (.terms,5)} ⟨9,9⟩ pair = [8] ∧
    deadlines b .presentation {blank with different:=some (.law,0)} ⟨9,9⟩ pair = [1] ∧
    deadlines b .presentation blank ⟨9,9⟩ [sent 1 1 11 (some 3)] = [] ∧
    deadlines b .receipt blank ⟨9,9⟩ [sent 1 1 10 (some 7),sent 2 2 10 (some 3)] = [10] ∧
    deadlines b .receipt {blank with clause:=⟨.contract,.dependent .days,none⟩} ⟨9,9⟩ pair = [] ∧
    legacy 4 0 = false ∧ legacy 5 6 = true ∧ legacy 6 6 = false ∧
    insist .withinReasonable b .receipt blank ⟨6,9⟩ ⟨4,9⟩ [sent 1 6 10 (some 6)] = true ∧
    insist .still b .receipt {blank with excludeInitiative:=some .law} ⟨6,9⟩ ⟨4,9⟩ [] = false ∧
    insist .still b .receipt {blank with different:=some (.terms,5)} ⟨6,9⟩ ⟨4,9⟩ [] = true := by decide
end Dogma.DemandTime

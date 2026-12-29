import Dogma.Liquidated
import Obligations.SuretyChange



set_option autoImplicit false
namespace Dogma.Personal.Amend

structure Terms where
  amount : Nat
  date : Nat
  deriving Repr, DecidableEq
structure Change where
  key : Key
  day : Nat
  terms : Terms
  timeRisk : Bool
  otherHarm : Bool := false
structure Specific where
  key : Key
  received : Nat
  coversFrom : Nat
structure Advance where
  explicit : Bool := false
  maxAmount : Option Nat := none
  latest : Option Nat := none
inductive Scope where | whole | severable deriving Repr, DecidableEq

def assents (c : Change) (cut known : Nat) (xs : List Specific) :=
  xs.any fun v => v.key == c.key && decide (v.received ≤ known) && decide (v.coversFrom ≤ cut)

theorem specific_iff (c cut known xs) : assents c cut known xs = true ↔
    ∃ y ∈ xs, y.key = c.key ∧ y.received ≤ known ∧ y.coversFrom ≤ cut := by
  simp [assents,List.any_eq_true,and_assoc]



def harmless (a : Terms) (c : Change) (p : Advance) :=
  !c.timeRisk && decide (c.terms.amount ≤ a.amount) &&
    (!p.explicit || decide (c.terms.date ≤ a.date) ||
     p.latest.all (fun d => decide (c.terms.date ≤ d)))

def allowedDate (a : Terms) (c : Change) (p : Advance) :=
  p.explicit && p.latest.any (fun d => decide (c.terms.date ≤ d)) &&
    decide (a.date ≤ c.terms.date)

def DateRange (a : Terms) (c : Change) (p : Advance) :=
  p.explicit=true ∧ (∃ d, p.latest=some d ∧ c.terms.date ≤ d) ∧ a.date ≤ c.terms.date

theorem date_iff (a c p) : allowedDate a c p = true ↔ DateRange a c p := by
  cases w : p.latest <;> simp [allowedDate,DateRange,w,Option.any,and_assoc]

def stays (a : Terms) (c : Change) (p : Advance) :=
  !c.otherHarm && (harmless a c p ||
    ((decide (c.terms.amount ≤ a.amount) ||
      (p.explicit && p.maxAmount.any (fun m => decide (c.terms.amount ≤ m)))) &&
    ((!c.timeRisk && decide (c.terms.date ≤ a.date)) || allowedDate a c p)))

def Safe (a : Terms) (c : Change) (p : Advance) :=
  c.otherHarm = false ∧
    ((c.timeRisk=false ∧ c.terms.amount ≤ a.amount ∧
      (p.explicit=false ∨ c.terms.date ≤ a.date ∨ ∀ d, p.latest=some d → c.terms.date ≤ d)) ∨
    ((c.terms.amount ≤ a.amount ∨ (p.explicit=true ∧ ∃ m, p.maxAmount=some m ∧ c.terms.amount ≤ m)) ∧
     ((c.timeRisk=false ∧ c.terms.date ≤ a.date) ∨ DateRange a c p)))

theorem scope_iff (a c p) : stays a c p = true ↔ Safe a c p := by
  cases h : p.maxAmount <;> cases w : p.latest <;>
    simp [stays,harmless,Safe,date_iff,h,w,Option.any,Option.all,and_assoc,or_assoc]

def limited (v : Scope) (a : Terms) (c : Change) (p : Advance) :=
  let q := min a.amount c.terms.amount
  if v == .severable && p.explicit && !c.otherHarm then
    Terms.mk (min c.terms.amount (max a.amount (p.maxAmount.getD a.amount)))
      (if allowedDate a c p then c.terms.date else a.date)
  else {a with amount:=q}

def terms (v : Scope) (a : Terms) (c : Change) (p : Advance) (xs : List Specific) (cut known : Nat) :=
  if cut < c.day then (a,a) else
  (c.terms,if assents c cut known xs || stays a c p then c.terms else limited v a c p)

theorem reading_iff (v a c p xs cut known z) :
    terms v a c p xs cut known = z ↔
    (cut < c.day ∧ (a,a) = z) ∨ (c.day ≤ cut ∧
      (((∃ y ∈ xs, y.key=c.key ∧ y.received ≤ known ∧ y.coversFrom ≤ cut) ∨ Safe a c p) ∧
       (c.terms,c.terms)=z ∨
       (¬ ((∃ y ∈ xs, y.key=c.key ∧ y.received ≤ known ∧ y.coversFrom ≤ cut) ∨ Safe a c p)) ∧
       (c.terms,limited v a c p)=z)) := by
  simp only [terms,← specific_iff,← scope_iff,Bool.or_eq_true]
  by_cases h : cut < c.day
  · simp [h,Nat.not_le_of_gt h]
  · simp only [h,if_false,Nat.le_of_not_lt h,false_and,false_or,true_and]
    by_cases k : assents c cut known xs = true ∨ stays a c p = true <;> simp [k]

theorem corridor (v a c p xs cut known) :
    let z := terms v a c p xs cut known
    min a.amount z.1.amount ≤ z.2.amount ∧ z.2.amount ≤ z.1.amount := by
  simp only [terms,limited]
  repeat' first | split | (dsimp only; omega) | omega

def ordinary (x r f cut known : Nat) :=
  let z := terms .whole ⟨100,7⟩ ⟨1,4,⟨x,7⟩,false,false⟩ {} [⟨1,r,f⟩] cut known
  (z.1.amount,z.2.amount,z.1.amount-z.2.amount)

theorem base (x r f cut known : Nat) :
    let a := if cut < 4 then 100 else x
    let b := if r ≤ known ∧ f ≤ cut then a else min a 100
    ordinary x r f cut known = (a,b,a-b) := by
  simp [ordinary,terms,assents,stays,limited,harmless,allowedDate,Option.any]
  repeat' first | split | (dsimp only; omega) | omega

def rise (v : Scope) (max : Option Nat) (xs : List Specific := []) (known := 6) :=
  terms v ⟨105,12⟩ ⟨8,4,⟨110,12⟩,false,false⟩ ⟨true,max,none⟩ xs 5 known

def delay (bound : Option Nat) (risk : Bool) :=
  terms .whole ⟨100,12⟩ ⟨8,4,⟨100,24⟩,risk,false⟩ ⟨true,some 120,bound⟩ [] 5 5

theorem rate :
    (rise .whole none).1.amount=110 ∧ (rise .whole none).2.amount=105 ∧
    (rise .whole (some 120)).2.amount=110 ∧ (rise .whole (some 110)).2.amount=110 ∧
    (rise .whole (some 108)).2.amount=105 ∧ (rise .severable (some 108)).2.amount=108 ∧
    (rise .whole none [⟨8,7,4⟩]).2.amount=105 ∧ (rise .whole none [⟨8,7,4⟩] 7).2.amount=110 ∧
    (rise .whole none [⟨7,7,4⟩] 7).2.amount=105 ∧ (rise .whole none [⟨8,7,6⟩] 7).2.amount=105 ∧
    (delay none true).2.date=12 ∧ (delay (some 23) true).2.date=12 ∧
    (delay (some 24) true).2.date=24 ∧ (delay none false).2.date=24 := by
  repeat' first | apply And.intro | rfl


theorem successive :
    let prev := rise .whole none
    let next : Change := ⟨9,5,⟨109,12⟩,false,false⟩
    (terms .whole prev.1 next {} [] 6 6).2.amount=109 ∧
    (terms .whole prev.2 next {} [] 6 6).2.amount=105 := by exact ⟨rfl,rfl⟩

end Dogma.Personal.Amend

import Dogma.DesignationCases
import Obligations.SuretyExtinction


set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000
namespace Dogma.Personal.Cash
open Obligations.Surety

def left (p : PrincipalParts) (x : Nat) := (p.apply x).remaining
def series (p : PrincipalParts) : List Nat → PrincipalParts
  | [] => p
  | x::xs => series (left p x) xs

theorem payment (p : PrincipalParts) (x : Nat) :
    (left p x).secured = min p.secured (p.secured+p.unsecured-x) ∧
    (left p x).unsecured = p.unsecured-x ∧
    (p.apply x).surplus = x-(p.secured+p.unsecured) := by
  simp only [left,PrincipalParts.apply]
  omega

theorem cumulative (p : PrincipalParts) (xs : List Nat) :
    series p xs = left p (xs.foldr (fun a b => a+b) 0) := by
  induction xs generalizing p with
  | nil => cases p; simp [series,left,PrincipalParts.apply]
  | cons x xs ih =>
    simp only [series,List.foldr,ih]
    have pair (a b : PrincipalParts) (h : a.secured = b.secured) (g : a.unsecured = b.unsecured) : a=b := by
      cases a; cases b; simp_all
    apply pair <;> simp only [(payment _ _).1,(payment _ _).2.1] <;> omega

def Keep (n c x k : Nat) :=
  ∃ payFree payCovered, payFree=min (n-c) x ∧ payFree+payCovered=min x n ∧ k+payCovered=c

theorem exact (n c x k : Nat) (limit : c ≤ n) :
    (left ⟨c,n-c⟩ x).secured=k ↔ Keep n c x k := by
  rw [(payment _ _).1]
  dsimp only [Keep]
  constructor
  · intro h
    exact ⟨min (n-c) x,min (x-(n-c)) c,rfl,by omega,by omega⟩
  · rintro ⟨a,b,u,v,w⟩
    omega

theorem single :
    (left ⟨50,50⟩ 50).secured = 50 ∧ (left ⟨50,50⟩ 70).secured = 30 ∧
    series ⟨50,50⟩ [40,30] = ⟨30,0⟩ ∧
    (PrincipalParts.apply ⟨50,50⟩ 120).surplus = 20 ∧
    (PrincipalParts.apply ⟨50,50⟩ 50 .securedFirstByAgreement).remaining.secured = 0 := by
  repeat' first | apply And.intro | rfl

open Destination

def settled (es : List Entry) := es.map fun e => Share.mk e e.bond.units

theorem settled_sum (es : List Entry) : spent (settled es) = principal es := by
  induction es with
  | nil => rfl
  | cons e es ih => simp only [settled,List.map,spent,principal] at *; rw [ih]

def unrestricted (p : Payment) (es : List Entry) :=
  sameKind p es && es.all (fun e => e.due.any (fun d => decide (d ≤ p.whenPaid.day))) &&
    decide (principal es ≤ p.units)



def distribute (r : Rule) (p : Payment) (es : List Entry) (s : Signal) :=
  match s with
  | .absent => if unrestricted p es then Result.mk (settled es) [] none (p.units - principal es)
               else report r p es s usual
  | _ => report r p es s usual

theorem full_iff (p : Payment) (es : List Entry) :
    unrestricted p es = true ↔ Pool p es ∧
      (∀ e ∈ es, ∃ d, e.due = some d ∧ d ≤ p.whenPaid.day) ∧ principal es ≤ p.units := by
  have due (e : Entry) : e.due.any (fun d => decide (d ≤ p.whenPaid.day)) = true ↔
      ∃ d, e.due = some d ∧ d ≤ p.whenPaid.day := by cases e.due <;> simp [Option.any]
  simp only [unrestricted,Bool.and_eq_true,pool_iff,List.all_eq_true,due,decide_eq_true_eq,and_assoc]

theorem balance (r : Rule) (p : Payment) (es : List Entry) (s : Signal) :
    let z := distribute r p es s
    spent z.rows + z.held = p.units ∧ ∀ x ∈ z.rows, x.received ≤ x.entry.bond.units := by
  have normal := conservation r p es s usual
  cases s <;> try exact normal
  dsimp only [distribute]
  split
  · next h =>
    have ok := ((full_iff _ _).mp h).2.2
    refine ⟨by dsimp only; rw [settled_sum]; omega,?_⟩
    intro x hx
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hx
    exact Nat.le_refl _
  · exact normal

def loans (d : Nat) := [debt 7 60 1 (some 5),debt 8 60 2 (some d),debt 9 60 3 (some 3) true]
def post (d n : Nat) (s := Signal.absent) := amounts (distribute extended (paid n) (loans d) s)

theorem three :
    post 8 60 = (60,0,0,0,none) ∧ post 8 60 (named 9) = (0,0,60,0,none) ∧
    post 8 90 = (60,30,0,0,none) ∧ post 8 90 (named 9) = (30,0,60,0,none) ∧
    post 5 90 = (45,45,0,0,none) ∧ post 5 60 = (30,30,0,0,none) ∧
    post 8 150 = (60,60,30,0,none) ∧ post 8 180 = (60,60,60,0,none) ∧
    post 5 200 = (60,60,60,20,none) ∧
    post 8 60 .unknown = (0,0,0,60,some .missingDirection) ∧
    amounts (best (loans 8) {} usual 90) = (60,0,0,30,some .carry) ∧
    amounts (best (loans 8) extended usual 180) = (0,0,0,180,some .accounts) := by
  repeat' first | apply And.intro | rfl

end Dogma.Personal.Cash

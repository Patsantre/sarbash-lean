import Dogma.Nonpayment



set_option autoImplicit false
namespace Dogma.Plural.ShareBack.Loss

def rows (s u : Nat) :=
  let a := s + u / 2
  let b := s + (u+1) / 2
  if u > s then [] else if a = b then [[a,b,s-u]] else [[a,b,s-u],[b,a,s-u]]

def Row (s u : Nat) (r : List Nat) :=
  u ≤ s ∧ ∃ x y, x + y = u ∧ x ≤ y+1 ∧ y ≤ x+1 ∧ r = [s+x,s+y,s-u]

theorem rows_iff (s u : Nat) (r : List Nat) :
    r ∈ rows s u ↔ Row s u r := by
  simp only [rows,Row]
  by_cases h : u > s
  · simp [h,show ¬u ≤ s by omega]
  rw [if_neg h]
  have w : u ≤ s := by omega
  constructor
  · split
    · intro v
      exact ⟨w,u/2,(u+1)/2,by omega,by omega,by omega,by simpa using v⟩
    · intro v
      rcases List.mem_cons.mp v with v|v
      · exact ⟨w,u/2,(u+1)/2,by omega,by omega,by omega,v⟩
      · exact ⟨w,(u+1)/2,u/2,by omega,by omega,by omega,by simpa using v⟩
  · rintro ⟨_,x,y,a,b,c,rfl⟩
    split <;> simp <;> omega

theorem exact_row (s v : Nat) (h : 2*v ≤ s) :
    rows s (2*v) = [[s+v,s+v,s-2*v]] := by
  simp [rows,show ¬2*v > s by omega,show (2*v+1)/2 = v by omega,
    show 2*v/2 = v by omega]

theorem singleUnit (s v : Nat) (h : 2*v+1 ≤ s) :
    rows s (2*v+1) =
      [[s+v,s+(v+1),s-(2*v+1)],[s+(v+1),s+v,s-(2*v+1)]] := by
  simp [rows,show ¬2*v+1 > s by omega,show (2*v+1)/2 = v by omega,
    show (2*v+1+1)/2 = v+1 by omega]
  omega

theorem balanced (s u x y z : Nat) (h : [x,y,z] ∈ rows s u) :
    x+y+z = 3*s ∧ x ≤ y+1 ∧ y ≤ x+1 ∧ z+u = s := by
  obtain ⟨w,a,b,j,k,l,g⟩ := (rows_iff ..).mp h
  simp at g
  omega

def table (s : Nat) : Table := [(10,s),(11,s),(12,s)]
def endOf (n : Nat) : Failure := ⟨12,n,true⟩
def scheme (s paid : Nat) (riskOnPayer : Bool) :=
  let w := endOf paid
  if !valid (table s) 10 w then [] else
    if riskOnPayer then [[s+(s-paid),s,paid]] else rows s (s-paid)

theorem connection (s paid v : Nat) (h : paid ≤ s) (w : v+v+paid=s) :
    scheme s paid false = [[s+v,s+v,paid]] ∧
    survive (table s) 10 (endOf paid) = some [(11,s+v)] := by
  have a : valid (table s) 10 (endOf paid) = true := by
    simp [valid,table,endOf,Many.distinct,byPerson,h] <;> omega
  have q : supplement (table s) 10 (endOf paid) = some v := by
    apply (exact ..).mpr
    refine ⟨(valid_iff ..).mp a,by simp [table],?_⟩
    simp [table,endOf,byPerson]; omega
  constructor
  · simp only [scheme,a,Bool.not_true,Bool.false_eq_true,if_false]
    rw [show s-paid=2*v by omega,exact_row _ _ (by omega),show s-2*v=paid by omega]
  · rw [survive,q];rfl

theorem liquidation :
    scheme 400 0 false = [[600,600,0]] ∧ scheme 400 200 false = [[500,500,200]] ∧
    scheme 400 400 false = [[400,400,400]] ∧ scheme 400 0 true = [[800,400,0]] ∧
    scheme 400 401 false = [] ∧ scheme 40 39 false = [[40,41,39],[41,40,39]] ∧
    survive (table 40) 10 (endOf 39) = none ∧
    survive (table 400) 10 {endOf 0 with ended:=false} = none ∧
    survive (table 400) 12 (endOf 0) = none := by decide

end Dogma.Plural.ShareBack.Loss

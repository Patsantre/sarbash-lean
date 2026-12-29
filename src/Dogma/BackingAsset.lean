import Dogma.BackingForms



set_option autoImplicit false
namespace Dogma.Backing.Asset

structure Fund where
  item : Key
  provider : Person
  beneficiary : Person
  deal : Deal
  principal : Key
  eligible : Bool
  value : Nat
  deriving DecidableEq, Repr

structure Rival where
  debtor : Person
  creditor : Person
  due : Nat
  deriving DecidableEq, Repr

def paired (q : Request) (item : Key) (a : Fund) (b : Rival) :=
  q.instrument.recognizes q.debt.id q.debt.basis && q.debt.basis==.contract && q.r.main.basis==.agreement &&
  role q.r.method .asset != .unstated && a.item == item && a.eligible &&
  a.provider == q.r.provider && a.beneficiary == q.r.beneficiary &&
  a.deal == q.r.main.deal && a.principal == q.r.main.key &&
  b.debtor == q.r.main.debtor && b.creditor != b.debtor && b.creditor != a.beneficiary

def Linked (q : Request) (item : Key) (a : Fund) (b : Rival) :=
  Current q.instrument q.debt ∧ q.debt.basis=.contract ∧ q.r.main.basis=.agreement ∧
  (q.r.method=.pledge ∨ q.r.method=.retention ∨ q.r.method=.securityPayment) ∧
  a.item=item ∧ a.eligible=true ∧ a.provider=q.r.provider ∧ a.beneficiary=q.r.beneficiary ∧
  a.deal=q.r.main.deal ∧ a.principal=q.r.main.key ∧ b.debtor=q.r.main.debtor ∧
  b.creditor≠b.debtor ∧ b.creditor≠a.beneficiary

theorem paired_iff (q i a b) : paired q i a b = true ↔ Linked q i a b := by
  simp only [paired,Linked,current_iff,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,(roles _).1,and_assoc]

structure Split where
  secured : Nat
  ordinary : Nat
  rest : Nat
  deriving DecidableEq, Repr

def other (a : Fund) (b : Rival) := if a.provider = b.debtor then b.due else 0

def divide (a : Fund) (b : Rival) (n : Nat) :=
  let u := min n a.value
  let v := min (other a b) (a.value-u)
  Split.mk u v (a.value-u-v)

def Priority (a : Fund) (b : Rival) (n : Nat) (z : Split) :=
  z.secured ≤ n ∧ z.ordinary ≤ other a b ∧ z.secured+z.ordinary+z.rest=a.value ∧
  (z.secured < n → z.ordinary=0 ∧ z.rest=0) ∧ (z.ordinary < other a b → z.rest=0)

theorem divide_iff (a b n z) : divide a b n = z ↔ Priority a b n z := by
  cases z
  simp [divide,Priority]
  omega

def share (q : Request) (item : Key) (a : Fund) (b : Rival) :=
  if paired q item a b then (capacity q).map (divide a b) else none

theorem share_iff (q item a b z) : share q item a b = some z ↔
    Linked q item a b ∧ ∃ n, capacity q = some n ∧ Priority a b n z := by
  by_cases h : paired q item a b = true
  · simp [share,h,←paired_iff,Option.map_eq_some',divide_iff]
  · simp [share,h,←paired_iff]

theorem first (q item a b z) (h : share q item a b = some z) (p : 0 < z.ordinary) :
    a.provider = b.debtor ∧ capacity q = some z.secured ∧ z.secured ≤ q.debt.due := by
  obtain ⟨_,n,w,u,v,_,k,_⟩ := (share_iff ..).mp h
  have own : a.provider = b.debtor := by
    by_cases r : a.provider = b.debtor
    · exact r
    · simp [other,r] at v; omega
  have size : z.secured=n := by omega
  rw [← size] at w
  have d := ((grant ..).mp w).2.2.2.2.2.2
  exact ⟨own,w,d ▸ (cap q.instrument q.debt).1⟩

theorem contractOnly (q item a b z) (h : share q item a b=some z) :
    q.debt.basis=.contract ∧ q.r.main.basis=.agreement := by
  obtain ⟨⟨_,p,r,_⟩,_⟩ := (share_iff ..).mp h
  exact ⟨p,r⟩

theorem mismatched (q item a b) (h : q.debt.basis≠.contract ∨ q.r.main.basis≠.agreement) :
    share q item a b=none := by
  cases k : share q item a b with
  | none => rfl
  | some z =>
    obtain ⟨u,v⟩ := contractOnly _ _ _ _ _ k
    exact False.elim (h.elim (fun g => g u) (fun g => g v))

open Forms
def rival : Rival := ⟨10,40,50⟩
def lot (who := 10) (value := 80) : Fund := ⟨81,who,20,17,7,true,value⟩

def wrong := {loanFile 10 1 10 with instrument:=namedEntry 1 8 60}

theorem examples :
    share wrong 81 (lot 10) rival=none ∧
    share (loanFile 10 1 10) 81 (lot 10) rival=some ⟨60,20,0⟩ ∧
    share (loanFile 10 1 10) 81 (lot 10 40) rival=some ⟨40,0,0⟩ ∧
    share (loanFile 10 1 30) 81 (lot 30) rival=some ⟨60,0,20⟩ ∧
    share (loanFile 10 2 10) 81 (lot 10) rival=some ⟨60,20,0⟩ ∧
    share (loanFile 10 4 10) 81 (lot 10) rival=some ⟨60,20,0⟩ ∧
    share (loanFile 10 4 10) 81 {lot 10 with eligible:=false} rival=none ∧
    share (loanFile 10 3 30) 81 (lot 30) rival=none ∧
    share (loanFile 10 7 30) 81 (lot 30) rival=none ∧
    share (loanFile 10 1 30) 81 (lot 10) rival=none ∧
    share (loanFile 10 1 10) 82 (lot 10) rival=none ∧
    share (loanFile 10 1 10) 81 (lot 10) {rival with debtor:=30}=none := by
  repeat' first | apply And.intro | rfl
def exampleFile := loanFile 10 1 10
def newBasis (g : Ground) :=
  {exampleFile with r:={exampleFile.r with main:={exampleFile.r.main with basis:=g}}}

theorem agreement_iff (g : Ground) :
    share (newBasis g) 81 (lot 10) rival=some ⟨60,20,0⟩ ↔ g=.agreement := by
  constructor
  · intro h;exact (contractOnly _ _ _ _ _ h).2
  · rintro rfl;rfl

theorem objection :
    share (newBasis .restitution) 81 (lot 10) rival=none ∧
    share {exampleFile with debt:={exampleFile.debt with basis:=.restitution}}
      81 (lot 10) rival=none ∧
    share {newBasis .restitution with debt:={exampleFile.debt with basis:=.restitution}}
      81 (lot 10) rival=none ∧
    share exampleFile 81 (lot 10 95) {rival with due:=20}=some ⟨60,20,15⟩ ∧
    share (loanFile 10 1 30) 81 (lot 30 95) {rival with due:=20}=some ⟨60,0,35⟩ := by
  repeat' first | apply And.intro | rfl

end Dogma.Backing.Asset

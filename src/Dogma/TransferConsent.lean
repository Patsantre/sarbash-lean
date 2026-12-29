import Dogma.Attribution



set_option autoImplicit false
namespace Dogma.TransferConsent
open Actor

inductive Voice where | creditor | oldDebtor | enteringDebtor
  deriving Repr, DecidableEq

structure Ballot where
  debt : Key
  deal : Deal
  incoming : Person
  person : Person
  decision : Bool
  deriving Repr, DecidableEq

def who (v : Voice) (b : Bond) (incoming : Person) :=
  match v with
  | .creditor => b.creditor
  | .oldDebtor => b.debtor
  | .enteringDebtor => incoming

def vote (b : Bond) (next person : Person) (x : Ballot) :=
  x.debt == b.key && x.deal == b.deal && x.incoming == next && x.person == person

def Same (b : Bond) (next person : Person) (x : Ballot) :=
  x.debt = b.key ∧ x.deal = b.deal ∧ x.incoming = next ∧ x.person = person

def response (b : Bond) (next person : Person) (xs : List Ballot) : Evidence :=
  xs.foldr (fun x y =>
    if vote b next person x then (Evidence.ofOption (some x.decision)).meet y else y) .unknown

theorem audit (b : Bond) (next person : Person) (xs : List Ballot) (a : Bool) :
    (response b next person xs).allows a = true ↔
    ∀ x ∈ xs, Same b next person x → x.decision = a := by
  induction xs with
  | nil => simp [response,Evidence.allows]
  | cons x xs ih =>
    have h : vote b next person x = true ↔ Same b next person x := by
      simp [vote,Same,and_assoc]
    have hm : (Evidence.ofOption (some x.decision)).allows a = true ↔ x.decision = a := by
      cases x.decision <;> cases a <;> decide
    simp only [response,List.foldr_cons] at *
    rw [List.forall_mem_cons]
    by_cases p : Same b next person x
    · rw [if_pos (h.mpr p),Evidence.meet_iff,hm,ih]
      simp [p]
    · rw [if_neg (mt h.mp p),ih]
      simp [p]



def voidForLack (v : Voice) (b : Bond) (next : Person) (xs : List Ballot) :=
  Evidence.conclude (response b next (who v b next) xs).options (!·)

theorem obstacle_iff (v : Voice) (b : Bond) (next : Person) (xs : List Ballot) (a : Bool) :
    (voidForLack v b next xs).allows a = true ↔
    ∀ x ∈ xs, Same b next (who v b next) x → x.decision = !a := by
  simp only [voidForLack,Evidence.conclude_iff,Evidence.option_iff,audit]
  constructor
  · rintro ⟨c,h,hc⟩
    have t : c = !a := by rw [← hc]; simp
    exact t ▸ h
  · exact fun h => ⟨!a,h,by simp⟩

def ballots : List Ballot := [⟨7,17,30,10,true⟩,⟨7,17,30,30,true⟩]
def against : Ballot := ⟨7,17,30,20,false⟩

theorem change_role :
    voidForLack .creditor factory.principal 30 ballots = .unknown ∧
    voidForLack .creditor factory.principal 30 (against::ballots) = .yes ∧
    voidForLack .oldDebtor factory.principal 30 (against::ballots) = .no ∧
    voidForLack .enteringDebtor factory.principal 30 (against::ballots) = .no ∧
    voidForLack .creditor factory.principal 30 ({against with debt:=6}::ballots) = .unknown ∧
    voidForLack .creditor factory.principal 30 ({against with decision:=true}::against::ballots) = .conflict ∧
    factory.assigned = true ∧ factory.principal.answer.against = 10 := by decide
end Dogma.TransferConsent

import Dogma.Intercreditor




set_option autoImplicit false
namespace Dogma.Rank.Order

abbrev Schedule := List Bond
abbrev Signatures := List (Person × Schedule)

inductive Reading where | anyKind | alike
  deriving DecidableEq, Repr

def fixed : Schedule → Bool
  | [] => true
  | x :: xs => xs.all (fun y => x.deal != y.deal || x.key != y.key) && fixed xs

def Stable : Schedule → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, x.deal ≠ y.deal ∨ x.key ≠ y.key) ∧ Stable xs

theorem stable_iff (xs) : fixed xs = true ↔ Stable xs := by
  induction xs with
  | nil => simp [fixed,Stable]
  | cons x xs ih => simp [fixed,Stable,List.all_eq_true,ih]

def consent (xs : Schedule) (ss : Signatures) (x : Bond) :=
  ss.any fun s => s.1 == x.creditor && s.2 == xs

theorem signs_iff (xs ss x) : consent xs ss x = true ↔ (x.creditor,xs) ∈ ss := by
  simp only [consent,List.any_eq_true,Bool.and_eq_true,beq_iff_eq]
  exact ⟨fun ⟨⟨a,b⟩,m,h,k⟩ => by dsimp at h k; subst a b; exact m,
    fun h => ⟨_,h,rfl,rfl⟩⟩

def agreed (r : Reading) (debtor : Person) (xs : Schedule) (ss : Signatures) :=
  fixed xs &&
  xs.any (fun x => xs.any fun y => x.creditor != y.creditor) &&
  xs.all (fun x => x.debtor == debtor && x.creditor != debtor && consent xs ss x &&
    (r == .anyKind || xs.all fun y => x.object == y.object))

def Collective (r : Reading) (d : Person) (xs : Schedule) (ss : Signatures) :=
  Stable xs ∧ (∃ x ∈ xs, ∃ y ∈ xs, x.creditor ≠ y.creditor) ∧
    ∀ x ∈ xs, x.debtor = d ∧ x.creditor ≠ d ∧ (x.creditor,xs) ∈ ss ∧
      (r = .anyKind ∨ ∀ y ∈ xs, x.object = y.object)

theorem agreed_iff (r d xs ss) : agreed r d xs ss = true ↔ Collective r d xs ss := by
  simp [agreed,Collective,stable_iff,List.any_eq_true,List.all_eq_true,signs_iff,and_assoc]



theorem pair (c : Pact) (ok : quoted c = true) :
    ∃ hypothetical, agreed .alike c.junior.debtor [c.senior,c.junior] hypothetical = true := by
  refine ⟨[(c.senior.creditor,[c.senior,c.junior]),(c.junior.creditor,[c.senior,c.junior])],?_⟩
  obtain ⟨d,k,a,b,i,_,_,_,_,_,o⟩ := (quoted_iff _).mp ok
  rw [d] at a
  simp [agreed_iff,Collective,Stable,d,k,i,Ne.symm i,o,a,b,Ne.symm k,Ne.symm a,Ne.symm b]

def bank3 := credit 9 40 90
def three : Schedule := [pact.senior,pact.junior,bank3]
def signatures (xs : Schedule) : Signatures := [(20,xs),(30,xs),(40,xs)]
def inKind : Schedule := [pact.senior,pact.junior,{bank3 with object:=.thing 3}]
def differentDebtor : Schedule := [pact.senior,pact.junior,{bank3 with debtor:=11}]
def collision : Schedule := [pact.senior,pact.junior,{pact.junior with units:=40}]

theorem threeBanks :
    agreed .alike 10 three (signatures three) = true ∧
    agreed .anyKind 10 three [(20,three),(30,three),(40,three.reverse)] = false ∧
    agreed .anyKind 10 three [(20,three),(30,three)] = false ∧
    agreed .anyKind 10 [bank3,bank3] [(40,[bank3,bank3])] = false ∧
    agreed .anyKind 10 inKind (signatures inKind) = true ∧
    agreed .alike 10 inKind (signatures inKind) = false ∧
    agreed .alike 10 differentDebtor (signatures differentDebtor) = false ∧
    agreed .anyKind 10 differentDebtor (signatures differentDebtor) = false ∧
    agreed .anyKind 10 (bank3::three) (signatures (bank3::three)) = false ∧
    agreed .anyKind 10 collision (signatures collision) = false := by decide

end Dogma.Rank.Order

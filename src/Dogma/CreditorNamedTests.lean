import Dogma.CreditorNamedShare
set_option autoImplicit false
set_option maxHeartbeats 5600000
set_option maxRecDepth 24000
namespace Dogma.Rank.Order.Pool.Terms.Named.Tests
def a := credit 71 20 6
def b := credit 72 20 6
def c := credit 73 30 6
def base : Draft := ⟨49,10,1,4,false,[a,b,c],
  [.both (.atom (.calls 20)) (.deny (.atom (.calls 30))),.atom (.band 20 3 3)]⟩
def signed (d : Text) : Votes := [(20,d),(30,d)]
def spec (b : Bond) (n : Nat) : Clause Test := .atom (.right b n n)
def previous : Text := ⟨base,[]⟩
def one : Text := ⟨base,[spec a 1]⟩
def two : Text := ⟨base,[spec a 2]⟩
def split (x y : Nat) (s := b) : Behaviour := ⟨[(a,x),(s,y),(c,1)],[20]⟩
def value (d : Text) := inspect d (signed d)
def bad : Text := ⟨base,[spec a 1,spec a 2]⟩
def priority : Text := ⟨{base with queue:=true},one.clauses⟩
def alien : Text := ⟨base,[spec {a with creditor:=30} 1]⟩
def duplicate : Text := ⟨{base with claims:=[a,a,c]},one.clauses⟩

theorem different :
    split 1 2 ∈ plans previous ∧ split 2 1 ∈ plans previous ∧
    valid previous (signed previous) = true ∧
    value one = some [split 1 2] ∧ value two = some [split 2 1] ∧
    value priority = some [] ∧ value bad = some [] ∧
    inspect one [(20,one),(30,two)] = none ∧
    inspect one [(20,one),(10,one)] = none ∧ value duplicate = none ∧
    value alien = none ∧
    value ⟨base,[.deny (spec {a with deal:=8} 2)]⟩ = none := by decide

def z := {b with key:=71,deal:=8}
def joined : Text :=
  ⟨{base with claims:=[a,z,c]},[.both (.either (spec a 1) (spec a 2))
    (.deny (spec z 1)),.atom (.person (.band 30 1 1))]⟩
def mostly : Text := ⟨{base with queue:=true,conditions:=[.atom (.calls 30),.deny (.atom (.calls 20))]},
    [spec a 4,spec b 0,spec c 0]⟩
theorem separate :
    value joined = some [split 1 2 z] ∧
    value mostly = some [⟨[(a,4),(b,0),(c,0)],[30]⟩] ∧
    inspect joined (signed one) = none ∧
    value ⟨base,[.either (spec a 1) (spec z 2)]⟩ = none := by decide

end Dogma.Rank.Order.Pool.Terms.Named.Tests

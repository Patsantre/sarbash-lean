import Dogma.ChattelPrice
set_option autoImplicit false
namespace Dogma.Redress.Chattel.Price
open Exchange

theorem allDue (m v f) (s : Sale) (h r es w)
    (law : s.rule.special≠some true) (deal : s.rule.agreed≠some true)
    (ok : hear m v f s h r es=some (.grant w)) :
    ∃ u, s.x.filed=some u ∧ Received s.price (date m f u) es s.price.units := by
  obtain ⟨_,u,a,_,_,⟨p,valid,_,paid,permission⟩,_⟩ := (grant_iff ..).mp ok
  refine ⟨u,a,?_⟩
  rcases permission with ((yes|⟨_,yes⟩)|enough)
  · contradiction
  · contradiction
  have cap : volume s.price (date m f u) es ≤ s.price.units := valid.2.2.2.2
  rw [← received_iff] at paid ⊢
  rw [paid] at cap ⊢
  rw [Nat.add_mul,Nat.one_mul] at enough
  exact Nat.le_antisymm cap (Nat.le_trans (Nat.le_add_left _ _) enough)

namespace Tests
open Chattel.Trials
def cash : Bond := ⟨44,4,6,.agreement,6,2,.doAct,.money 1,100⟩
def sale : Sale := ⟨a,cash,1,{}⟩
def pay (n : Nat) := sent cash n 31 ⟨9,1⟩
def add := sent cash 1 32 ⟨9,3⟩
def take := sent a.debt 1 33 ⟨9,4⟩
def ask (es : Batch.Entries) (m := When.filing) (opt : Batch.Rule := {}) :=
  hear m .direct f {sale with rule:=opt} .debtor (req a) es

theorem payment :
    order .direct .pending f [a] a .debtor (req a)=some .creation ∧
    ask []=some .blocked ∧ ask [pay 99]=some .blocked ∧
    ask [pay 100]=some (.grant .creation) ∧
    ask [pay 99,add]=some .blocked ∧ ask [pay 99,add] .judgment=some (.grant .creation) ∧
    ask [pay 99,{add with time:=⟨9,2⟩}]=some (.grant .creation) ∧
    ask [pay 100,take]=some .delivered ∧
    ask [pay 101]=none ∧ ask [pay 100,pay 100]=none := by
  repeat' first | apply And.intro | rfl

theorem basis :
    ask [] .filing {agreed:=some true}=some (.grant .creation) ∧
    ask [] .filing {special:=some true,agreed:=some false}=some (.grant .creation) ∧
    ask [] .filing {special:=some false,agreed:=some true}=some .blocked ∧
    ask [{pay 100 with deal:=5}]=none ∧
    ask [sent {cash with debtor:=7} 100 31 ⟨9,1⟩]=none ∧
    ask [sent {cash with object:=.money 2} 100 31 ⟨9,1⟩]=none ∧
    hear .filing .direct f {sale with price:={cash with debtor:=7}} .debtor (req a)
      [sent {cash with debtor:=7} 100 31 ⟨9,1⟩]=none ∧
    hear .filing .direct f sale (.acquired 9 .owner true) (req a) [pay 100]=some .noOrder := by
  repeat' first | apply And.intro | rfl

end Tests
end Dogma.Redress.Chattel.Price

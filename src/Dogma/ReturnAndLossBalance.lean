import Dogma.ReturnAndLossNet




set_option autoImplicit false
namespace Dogma.Cession.Exchange.ReturnAndLoss

def unused (x : Line) := x.money - x.applied + x.account.extra

def remainder (i : Inventory) (p : Routing) (s : Statement) :=
  unassigned i p i.b.s.entries + unused s.back + unused s.interest + unused s.other

theorem uncancelled {i v p u s} (h : Correct i v p u s) (l) :
    (s.line l).account.credited + unused (s.line l) = (s.line l).money := by
  obtain ⟨_,a,b⟩ := (movements h).2 l
  unfold unused
  omega

theorem reconciliation {i v p u s} (h : Correct i v p u s) :
    s.net + incomingTotal i i.b.s.entries =
      s.claim.refund + s.claim.damage + remainder i p s := by
  have k := (conservation h).2.2.2
  have t := (movements h).1
  have a := uncancelled h .price
  have b := uncancelled h .interest
  have c := uncancelled h .furtherLoss
  simp only [Statement.line] at a b c
  unfold remainder
  omega

theorem fullReceipt {i v p u s} (h : Correct i v p u s)
    (gross : incomingTotal i i.b.s.entries=s.claim.refund + s.claim.damage) :
    s.net = remainder i p s ∧
    (s.net=0 ↔ unassigned i p i.b.s.entries=0 ∧
      ∀ l, (s.line l).money=(s.line l).applied ∧ (s.line l).account.extra=0) := by
  have w := reconciliation h
  have z : s.net = remainder i p s := by omega
  refine ⟨z,?_⟩
  rw [z]
  have rule (l) : unused (s.line l)=0 ↔
      (s.line l).money=(s.line l).applied ∧ (s.line l).account.extra=0 := by
    have g := ((movements h).2 l).2.1
    unfold unused
    omega
  simp only [←rule,remainder]
  constructor
  · intro e
    refine ⟨by omega,fun l => ?_⟩
    cases l <;> simp only [Statement.line] <;> omega
  · rintro ⟨f,g⟩
    have a := g .price
    have b := g .interest
    have c := g .furtherLoss
    simp only [Statement.line] at a b c
    omega
end Dogma.Cession.Exchange.ReturnAndLoss

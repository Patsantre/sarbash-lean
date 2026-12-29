import Dogma.PartialExchangeTests


set_option autoImplicit false
namespace Dogma.PartialExchange
open Exchange Exchange.Batch Redress Redress.ExchangeFile

theorem noDraw {d s c p t} (h : Protected d s c p t) (u w) :
    answer u d s c p t = (some .lawful,none) ∧ collect u d s c p t w = false := by
  obtain ⟨e,f⟩ := denial u _ _ _ _ _ h
  simp [answer,e,f,collect,Option.any]

theorem bounds {d a t u s c p w} (h : Protected d s c p t)
    (k : collect u d s (some a) p t w = true) : c ≠ some a := by
  intro eq
  rw [eq] at h
  rw [(noDraw h u w).2] at k
  contradiction

namespace Control
open Tests
def wrongNotice : Act :=
  {stop with v:={stop.v with declaration:={stop.v.declaration with
    what:={stop.v.declaration.what with toWhom:=99}}}}

def see (a : Act) (p : Petition) :=
  (evaluate .both part a buyer p endAt).map fun q =>
    (q.canSuspend,q.actual,q.seller)

theorem different :
    see stop (against stop)=some (true,some ⟨10,30,0⟩,free) ∧
    see stop seller=some (true,some ⟨10,30,0⟩,dueEight) ∧
    see wrongNotice (against wrongNotice)=some (true,none,(none,none)) ∧
    see exit31 (against exit31)=some (false,none,(none,none)) ∧
    see exit31 overClaim=some (false,none,dueEight) := by
  repeat' first | apply And.intro | rfl

theorem remaining :
    cut (sale 1 9) .abandon 30=true ∧ cut (sale 1 10) .abandon 30=true ∧
    cut (sale 1 11) .abandon 30=false ∧ cut (sale 1 11) .abandon 29=true ∧
    cut (sale 2 11) .abandon 29=false ∧ cut (sale 2 11) .abandon 20=true := by
  repeat' first | apply And.intro | rfl

end Control
end Dogma.PartialExchange

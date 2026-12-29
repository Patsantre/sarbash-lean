import Obligations.PluralObligation





namespace Obligations.PluralObligation
namespace Recourse

variable {n face : Nat}
abbrev External (n face : Nat) := Account (Exposure.solidaryDebtors (n := n) (face := face))



def initialExcess (a : External n face) (shares : Division n face) (payer : Fin n) : Nat :=
  a.attributed payer - shares.amount payer



def betweenTwo {Party Act : Type} (a : External 2 face) (shares : Division 2 face)
    (p : Parties Party 2) (pay : Nat → Act) (payer other : Fin 2) (previouslyReceived : Nat) :
    Option (Obligation Party Act) :=
  if other = payer then none else
    Money.paymentDuty (p.member other) (p.member payer) pay
      (initialExcess a shares payer - previouslyReceived)



inductive Recovery (shares : Division n face) (payer : Fin n) where
  | ordinary
  | loss (failed : Fin n) (otherThanPayer : failed ≠ payer) (unpaid : Nat)
      (withinShare : unpaid ≤ shares.amount failed)




def Recovery.gross {shares : Division n face} {payer : Fin n}
    (recovery : Recovery shares payer) (target : Fin n) : Option Nat :=
  if target = payer then some 0 else
    match recovery with
    | .ordinary => some (shares.amount target)
    | .loss failed _ unpaid _ =>
        if target = failed then some 0
        else if unpaid % (n - 1) = 0 then some (shares.amount target + unpaid / (n - 1))
        else none




def afterFullPayment {Party Act : Type} (a : External n face) (shares : Division n face)
    (p : Parties Party n) (pay : Nat → Act) (payer target : Fin n)
    (recovery : Recovery shares payer) (previouslyReceived : Nat) :
    Except String (Option (Obligation Party Act)) := do
  if a.attributed payer ≠ face then throw "Требуется полное исполнение одним должником"
  let some gross := recovery.gross target | throw "Нужен порядок распределения остатка"
  return Money.paymentDuty (p.member target) (p.member payer) pay (gross - previouslyReceived)




def effectiveSetoff (a : External n face) (declarant : Fin n) (counterclaim : Nat) :
    External n face × Nat :=
  (a.post declarant counterclaim, counterclaim - a.creditable declarant counterclaim)

end Recourse
end Obligations.PluralObligation

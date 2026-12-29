import EqDInput
set_option autoImplicit false
namespace Compare.D
open Obligations Obligations.DebtAssumption Obligations.PluralObligation
set_option maxRecDepth 3000
set_option maxHeartbeats 1200000

def joint : Decision := ⟨.transferred,.solidary,some (stamp pact),some (stamp pact),false⟩
def startN (n : Nat) : Running Nat Nat n := {account := Account.start _}
def booked (n x : Nat) : Running Nat Nat n :=
  {account := (startN n).account.post 1 x
   incomingPayments := [⟨stamp (outlay x),x,.solidary⟩]
   credited := [(stamp (outlay x), x)]}
def posting (n x : Nat) :=
  (source (terms n) (stamp opening) cut).post (reference (terms n) pact.id)
    (fun _ => none) (startN n) joint 3 (stamp (outlay x)) ⟨3,1,1,x,.principal⟩

theorem oldPost (n x : Nat) (pos : 0 < x) (le : x ≤ n) :
    posting n x = .ok (booked n x) := by
  have cr : (startN n).account.creditable 1 x = x := by
    simp [startN,Account.start,Account.creditable,Account.claimAmount,Account.remaining,
      Account.received,Nat.min_eq_left le]
  unfold posting Source.post
  simp only [show (if (3 == (reference (terms n) pact.id).incoming) = true then
      (1 : Fin 2) else 0) = 1 from rfl, cr]
  simp [reference,terms,Life.VChecks.t,joint,source,Mode.owesOriginal,Mode.owesIncoming,
    pure,Except.pure,bind,Except.bind,cr,pos,Nat.ne_of_gt pos,booked]
  simp [startN]

def oldStep (n : Nat) (e : Row) (s : Running Nat Nat n) :
    Except Problem (ForInStep (Running Nat Nat n)) := do
  if let .external receipt := e.event then
    let f := fileN n 0
    let d ← f.agreement.decide f.facts e.time cut
    let u ← f.debt.post f.agreement.ref f.carriedCapacity s d e.id e.time receipt
    return .yield u
  return .yield s

def outRow (x : Nat) : Row :=
  ⟨7,3,stamp (outlay x),.external ⟨3,1,1,x,.principal⟩⟩
def payRow (r : Nat) : Row :=
  ⟨7,4,stamp (repay r),.internalPayment .subrogation 2 3 1 r⟩
def folded (n : Nat) (xs : List Row) : Except Problem (Running Nat Nat n × Decision) := do
  let s ← List.forIn.loop (oldStep n) xs (startN n)
  pure (s,joint)

theorem oldRun (n x : Nat) (pos : 0 < x) (le : x ≤ n) :
    (fileN n x).atTime cut cut = .ok (booked n x,joint) ∧
    ∀ r, (fileN n x [repay r]).atTime cut cut = .ok (booked n x,joint) := by
  have step : oldStep n (outRow x) (startN n) = .ok (.yield (booked n x)) := by
    change (do let s ← posting n x; pure (ForInStep.yield s) : Except Problem _) = _
    rw [oldPost n x pos le]; rfl
  constructor
  · change folded n [outRow x] = _
    unfold folded; rw [List.forIn.loop,step]; rfl
  intro r
  change folded n [outRow x,payRow r] = _
  unfold folded; rw [List.forIn.loop,step]; rfl

end Compare.D

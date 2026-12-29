import Storyline
set_option autoImplicit false
namespace Life.Model.Examples

def answers (i : Input) := see i (fun a =>
  (a.transfer.mode?,a.transfer.original,a.transfer.incoming,a.security.original.cover.value,
   a.security.incoming.cover.value,a.book.remaining))
def path (i : Input) (id : Nat) (s : Ledger.Path) :=
  see i (fun a => (a.review id s).map (fun c => (c.holder,c.debtor,c.due)))
def phase (i : Input) := see i (fun a => a.transfer.phase)
def pair (i : Input) := see i (fun a =>
  (a.security.original.together.value, a.security.original.isolated.value, a.book.remaining))
def first := {base with priority := .releaseFirst}
def second := {base with priority := .subsidiaryFirst}
def exchange := opposed 100 0 false ++ [e 9 10 (.offsetApplied 20 40)]
def two := [e 1 1 .opened,e 2 2 (.paid 20 10 20 30),e 3 2 (.paid 20 10 20 30)]
def dup := two ++ [e 3 2 (.paid 20 10 20 30)]
def refund := two ++ [e 4 3 (.paid 20 10 20 50)]
def returned := newPays ++ [e 5 5 (.paid 20 30 20 15)]
def rec := {base with reimbursements := [⟨5,4,.incomingRight 100 true⟩]}
def short := {sample 18 with through := some 17}
def partPaid := acceptance false false ++ [e 4 4 (.paid 30 10 20 30)]
def order1 := acceptance true false ++ [e 4 8 (.demand 30 100),e 5 8 (.demandReceived 4),
    e 6 8 (.replySent 4 true),e 7 8 (.replyReceived 6),e 8 8 (.remedies 4 0 0 false)]
def wrong := {base with link := some ⟨13,2,30,some 8⟩}
def delayed := roll.take 7 ++ [e 8 8 (.demand 20 100),e 9 8 (.demandReceived 8),
  e 10 9 (.replyDeadline 8 12),e 11 10 (.remedies 8 0 0 false)]
def notCovered := roll.take 7 ++ [e 8 19 (.paid 40 10 20 25)]
def paidLate := roll.take 7 ++ [e 8 18 (.paid 40 10 20 25)]
def unknownFunding := {base with funds := .unverified}
def simultaneous := double ++ (roll.drop 3).take 4
def sameHistory := acceptance false false
def veto := acceptance false true ++ [e 7 7 (.releaseDeclined 3 true)]
def badDebt := openSec ++ [⟨3,702,8,3,.paid 20 10 20 100⟩]
def badClaim := acceptance false true ++ [e 4 8 (.demand 20 100),e 5 9 (.releaseDeclined 3 true)]
def tie := openSec ++ [⟨3,701,2,2,.paid 20 10 20 10⟩]
def missingNotice := replacement.take 5
def weak := acceptance false true ++ [e 7 7 (.releaseDeclined 3 false)]
def wideApproved := approved.take 8
def odd : Input := ⟨⟨{t with principal := 101},4,acceptance false false ++
    [e 4 4 (.paid 30 10 20 101)]⟩, some 4, base⟩

theorem historyPair :
    answers (test sameHistory 7 cautious) =
      some (some .solidary,some true,some true,some true,none,100) ∧
    answers (test veto 7 cautious) =
      some (some .retained,some true,some true,some true,none,100) ∧
    result (test sameHistory 7 cautious) criterion = some true ∧
    result (test veto 7 cautious) criterion = none ∧
    result (test weak 7) mode = some .released := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem twoClauses :
    answers (test double 3) = some (some .priorityOpen,none,some true,none,none,100) ∧
    result (test double 3 first) oldParty = some false ∧
    result (test double 3 second) oldParty = some true ∧
    see (test double 3) (fun a => a.transfer.comparison?.map
       (fun c => (c.contextual,c.printed,c.blocked,c.enlarged))) =
       some (some (false,false,true,none)) ∧
    result (test simultaneous 18) mode = some .subsidiary ∧
    result (test simultaneous 18 wide) oldCover = some false ∧
    result (test simultaneous 18 printed) mode = some .printedVsSub :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem twoModes :
    result (test (acceptance false true) 3 printed) mode = some .printedVsRelease ∧
    result (test (acceptance false true) 3 unsettled) mode = some .releaseOpen ∧
    see (test order1 8) (fun a => (a.secondaryD,a.original.asPrimary,a.incoming.asPrimary)) =
      some (some 100,none,some 100) := ⟨rfl,rfl,rfl⟩

theorem receipt :
    phase (test replacement 4) = some .waitingDispatch ∧
    phase (test replacement 5) = some .waitingReceipt ∧
    phase (test replacement 6) = some .replacement ∧
    phase (test missingNotice 6) = some .waitingReceipt ∧
    result (test (swap true) 6) amount = some 80 ∧
    status (test (swap false) 6) =
      some (.money (.unknown 7 "обязанность лица 30 не установлена")) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem callBeforeClose :
    see (test missed 12) (fun a => (a.call.bind Hearing.within,a.security.original.maximum)) =
      some (some false,some 60) ∧
    status (sample 13 wrong) = some (.wrongCall 13 "нет такого требования к этому лицу в префиксе") ∧
    see (sample 13 (fallback base)) (fun a => a.call.map Hearing.within) = some (some none) :=
  ⟨rfl,rfl,rfl⟩

theorem twoTargets :
    see (test wideApproved 18 wide) (fun a => (a.security.original.covered,
      a.security.incoming.covered, a.book.remaining)) = some (some 60,some 60,100) ∧
    result (test (roll.take 7) 18 wide) newCover = some false ∧
    result (test (roll.take 7) 18 base) oldCover = some true ∧
    result (test (roll.take 7) 18 wide) oldCover = some false := ⟨rfl,rfl,rfl,rfl⟩

theorem noIndependence :
    result (test notCovered 19 base) amount = some 75 ∧
    result (test notCovered 19 wide) amount = none ∧
    result (test paidLate 18 wide) amount = some 75 ∧
    result (test paidLate 18 wide) oldCover = some false ∧
    result (test (limits 61) 8) amount = none ∧
    result (test (limits 60) 8 unknownFunding) amount = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem obstacles :
    pair (test (opposed 100 0 false) 9) = some (some false,some true,100) ∧
    pair (test (opposed 0 100 false) 9) = some (some false,some true,100) ∧
    pair (test (opposed 0 0 true) 9) = some (some false,some true,100) ∧
    pair (test (opposed 10 0 false) 9) = some (none,some true,100) ∧
    pair (test (opposed 0 0 false) 9) = some (some true,some true,100) ∧
    result (test (opposed 100 0 false) 9 brief) oldCap = some 60 ∧
    result (test exchange 10 withOffset) amount = some 60 ∧
    result (test exchange 10) amount = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem twice :
    result (test two 2) amount = some 40 ∧
    status (test dup 2) = some (.chronology (.atEvent 3 (e 3 2 (.paid 20 10 20 30))
       .duplicateDelivery)) ∧
    see (test refund 3) (fun a => (a.book.cash,a.book.remaining,a.book.excess)) =
      some (110,0,10) ∧ path (test refund 3) 4 .refund = some (.ok (20,10,10)) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem internalLimits :
    path (test newPays 4) 4 .equalPair = some (.ok (30,20,50)) ∧
    path (test newPays 4) 4 (.incomingRight 100 true) = some (.ok (30,20,100)) ∧
    path (test returned 5 rec) 4 (.incomingRight 100 true) = some (.ok (30,20,85)) ∧
    path (test returned 5 rec) 4 .equalPair = some (.error .incompatible) ∧
    result (test returned 5 rec) amount = some 0 ∧
    path (test partPaid 4) 4 (.incomingRight 30 false) = some (.ok (30,20,30)) ∧
    path (test partPaid 4) 4 (.incomingRight 30 true) = some (.error .notSoleFull) ∧
    path odd 4 .equalPair = some (.error .indivisible) ∧
    path (sample 16) 16 .suretyRight = some (.ok (40,20,25)) := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem refusals :
    status short = some (.incomplete (some 17) 18) ∧
    status (test tie 2) = some (.chronology (.atEvent 2 ⟨3,701,2,2,.paid 20 10 20 10⟩ (.tiedTime 2))) ∧
    status (test badDebt 2) = some (.chronology (.atEvent 2 ⟨3,702,8,3,.paid 20 10 20 100⟩
      (.foreignDebt 701 702))) ∧
    status (test badClaim 9) = some (.demand 4 20 "роль на дату предъявления не установлена") :=
  ⟨rfl,rfl,rfl,rfl⟩

def forks : List Version := [ver base (roll.take 7),ver wide (roll.take 7)]
def incomplete : Version := ⟨roll.take 7,none,base⟩
def alternativesFacts := [ver base (roll.take 7),ver base wideApproved]
theorem preserving :
    common (q 18) oldCover forks = none ∧ common (q 18) amount forks = some 100 ∧
    common (q 18) newCover alternativesFacts = none ∧
    common (q 18) amount [ver base (roll.take 7),incomplete] = none ∧
    common (q 18) amount [] = none ∧
    common (q 18) oldCover [ver base (roll.take 7)] = some true ∧
    common (q 18) oldCover [ver wide (roll.take 7)] = some false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem cannotMix :
    ¬ ∃ v ∈ [ver wide (roll.take 7),ver base wideApproved],
        read (q 18) newCover v = some true ∧ read (q 18) oldCover v = some false := by
  rintro ⟨v,m,n,h⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl | rfl
  · have no : read (q 18) newCover (ver wide (roll.take 7)) = some false := rfl
    rw [no] at n; contradiction
  · have yes : read (q 18) oldCover (ver base wideApproved) = some true := rfl
    rw [yes] at h; contradiction

end Life.Model.Examples

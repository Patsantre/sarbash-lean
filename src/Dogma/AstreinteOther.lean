import Dogma.AstreinteExecution
set_option autoImplicit false
set_option maxHeartbeats 5300000
namespace Dogma.Redress.Nature.Choice.Act.Execution
open Preserve
variable {α : Type}

def balanceAt (p c r t xs) :=
  if accepted p c r t && sound r t xs then some (Dogma.balance (duty r t) t xs) else none

theorem balanceOf (p c r t xs z) : balanceAt p c r t xs=some z ↔
    Execution p c r t ∧ sound r t xs=true ∧
    ∃ n,Received (duty r t) t xs n ∧ Balances (due r t) n z := by
  simp only [balanceAt,Defects.if_result,Bool.and_eq_true,valid,Option.some.injEq,balance_iff,and_assoc]
  rfl

theorem ledger (p c r t xs z) : statement p c r t xs=some z ↔
    balanceAt p c r t xs=some z ∧ tangible r.x.case.suit.obligation.object=true := by
  simp only [account,balanceOf,formerly]
  exact ⟨fun ⟨⟨a,b⟩,q⟩ => ⟨⟨a,q⟩,b⟩,fun ⟨⟨a,q⟩,b⟩ => ⟨⟨a,b⟩,q⟩⟩

def related (p c) (m : Matter) (r : Record) :=
  if order m r.x.case.suit r.x.case.date && m.given==r.delivered.map Receipt.e then
    balanceAt p c r m.t m.cash else none

def LinkedAct (p c) (m : Matter) (r : Record) (z : Account) :=
  Linked m r.x.case.suit r.x.case.date ∧ m.given=r.delivered.map Receipt.e ∧
  Execution p c r m.t ∧ sound r m.t m.cash=true ∧
  ∃ n,Received (duty r m.t) m.t m.cash n ∧ Balances (due r m.t) n z

theorem relates (p c m r z) : related p c m r=some z ↔ LinkedAct p c m r z := by
  simp only [related,LinkedAct,Defects.if_result,Bool.and_eq_true,beq_iff_eq,linked,balanceOf,and_assoc]

theorem old (p c m r z) : Compatible p c m (.decided r) (.decided z) ↔
    LinkedAct p c m r z ∧ tangible r.x.case.suit.obligation.object=true := by
  simp [Compatible,LinkedAct,ledger,balanceOf,and_assoc]



def jointly (p c) (a : Matter → List α) (m : Matter) (r : Record) :=
  if admissible m then
    (related p c m r).toList.bind (fun z => (a m).map (fun x => (z,x)))
  else []

theorem together (p c) (a : Matter → List α) (m r z x) :
    (z,x)∈jointly p c a m r ↔ Original m ∧ LinkedAct p c m r z ∧ x∈a m := by
  cases e : admissible m <;> cases h : related p c m r <;>
    simp [jointly,e,h,←original,←relates,Joint.collect,List.mem_map,and_assoc]
  exact and_comm

theorem prior (p c) (a : Matter → List α) (m r z x) :
    (Report.decided z,x)∈Preserve.join p c a m (.decided r) ↔
    (z,x)∈jointly p c a m r ∧ tangible r.x.case.suit.obligation.object=true := by
  rw [paths,old,together]
  simp [and_assoc,and_comm,and_left_comm]

theorem unaffected (p c) (a : Matter → List α) (m r z x) (h : LinkedAct p c m r z) :
    (z,x)∈jointly p c a m r ↔ (Report.ordinary,x)∈Preserve.join p c a m .ordinary := by
  simp [together,h,paths,show Compatible p c m .ordinary .ordinary from rfl]

theorem alongside (p c) (a : Matter → List α) (m r z x u y)
    (h : LinkedAct p c m r z) (k : Compatible p c m u y) :
    (z,x)∈jointly p c a m r ↔ (y,x)∈Preserve.join p c a m u := by
  rw [unaffected _ _ _ _ _ _ _ h,unchanged _ _ _ _ _ _ _ k]

def damages (p c) (m : Matter) (r : Record) (x : Loss) (g : Evidence) :=
  if x.id=r.x.case.number then [] else jointly p c (Preserve.ordinary x g) m r

theorem retained (p c m r x g a b) :
    (a,b)∈damages p c m r x g ↔
    x.id≠r.x.case.number ∧ Original m ∧ LinkedAct p c m r a ∧
    ∃ l,g.allows l=true ∧ Redress.demand m.i m.t x l (omit (duty r m.t) m.cash)=b := by
  by_cases k : x.id=r.x.case.number
  · simp [damages,k]
  by_cases h : Original m
  · have u (l) := payment m.i m.t x l m.cash r h.2.2.2.1 k
    simp [damages,k,together,h,Preserve.ordinary,List.mem_map,Evidence.option_iff,u]
  simp [damages,k,together,h]
end Dogma.Redress.Nature.Choice.Act.Execution

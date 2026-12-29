import Dogma.SoloGrant

set_option autoImplicit false
namespace Dogma.SoloGrant

def request (b : Bond) : Outstanding.Request :=
  ⟨b.deal,b.key,⟨b.creditor,b.debtor,b.conduct,b.object,1⟩⟩

def holder (c : Case) (n : Nat) :=
  let recipient := (obligation c).creditor
  match c.instrument.clause with
  | .ownership => if n=0 then c.owner else recipient
  | .atAgreement => recipient
  | .use => c.owner

structure Answer where
  undertaking : Bond
  received : Nat
  stillOwed : Bool
  owner : Person
  deriving Repr, DecidableEq

def inspect (c : Case) (k : Key) : Option Answer := do
  if properly c k && evidence c then
    let b := obligation c
    let v ← Outstanding.check b c.asOf (deliveries c) (request b)
    let n := volume b c.asOf (deliveries c)
    some ⟨b,n,v,holder c n⟩
  else none

def Title (c : Case) (n : Nat) (owner : Person) :=
  (c.instrument.clause=.ownership ∧
    (n=0 ∧ owner=c.owner ∨ n=1 ∧ owner=(obligation c).creditor)) ∨
  (c.instrument.clause=.atAgreement ∧ owner=(obligation c).creditor) ∨
  (c.instrument.clause=.use ∧ owner=c.owner)

def Position (c : Case) (k : Key) (a : Answer) :=
  Granted c k ∧ Inventory c ∧ a.undertaking=obligation c ∧
    Received (obligation c) c.asOf (deliveries c) a.received ∧
    (a.stillOwed=true ↔ a.received=0) ∧ Title c a.received a.owner

theorem rightful (c n y) (h : n ≤ 1) : holder c n=y ↔ Title c n y := by
  have dich : n=0 ∨ n=1 := by omega
  rcases dich with rfl|rfl <;> cases v : c.instrument.clause <;>
    simp [holder,Title,v,eq_comm]

theorem debt (c k) (g : Granted c k) (i : Inventory c) :
    Outstanding.check (obligation c) c.asOf (deliveries c) (request (obligation c)) =
      some (decide ((deliveries c).length = 0)) := by
  obtain ⟨_,_,_,_,dif,_,act,_,num⟩ := g
  have ok : Outstanding.allowed (obligation c) (deliveries c)=true := by
    simp [Outstanding.allowed,dif,act,num,Trace.ordered_iff,i.2.2.1]
  have r := (received_iff ..).mpr (actual c i)
  have le := i.2.2.2
  have dich : (deliveries c).length=0 ∨ (deliveries c).length=1 := by omega
  rcases dich with a|a <;>
    simp [Outstanding.check,ok,Bond.matches,balance,settle,request,num,r,a]

theorem one (c k a) : inspect c k = some a ↔ Position c k a := by
  have br (b : Bool) (r : Option Answer) : (if b then r else none) = some a ↔ b=true ∧ r=some a := by
    cases b <;> simp
  simp only [inspect,br,Bool.and_eq_true,grant_iff,history_iff,
    Position,and_assoc]
  apply and_congr_right
  intro g
  apply and_congr_right
  intro i
  rw [debt _ _ g i]
  simp only [bind,Option.bind,Option.some.injEq,←received_iff,(received_iff ..).mpr (actual c i)]
  constructor
  · rintro rfl
    exact ⟨rfl,rfl,by simp,(rightful _ _ _ i.2.2.2).mp rfl⟩
  · cases a with
    | mk b n v y =>
      dsimp
      rintro ⟨rfl,rfl,h,p⟩
      have d : decide ((deliveries c).length = 0) = v := by
        cases v <;> simp at h ⊢ <;> exact h
      rw [d,(rightful _ _ _ i.2.2.2).mpr p]

theorem payable (c k a) (ok : inspect c k=some a) :
    a.stillOwed=true ↔ Outstanding.Current (obligation c) c.asOf
      (deliveries c) (request (obligation c)) := by
  obtain ⟨g,i,_,paid,s,_⟩ := (one ..).mp ok
  have eq := ((received_iff ..).mpr paid).symm.trans ((received_iff ..).mpr (actual c i))
  rw [←Outstanding.current_iff,debt c k g i,s,eq,Option.some.injEq,decide_eq_true_eq]

theorem transfer (c k a) (ok : inspect c k=some a) (usual : c.instrument.clause=.ownership) :
    a.stillOwed=true ↔ a.owner=c.owner := by
  obtain ⟨⟨_,_,_,_,dif,start,_⟩,_,_,_,s,l⟩ := (one ..).mp ok
  simp [Title,usual] at l
  rcases l with ⟨u,v⟩|⟨u,v⟩
  · simp [s,u,v]
  · simp [s,u,v,start,Ne.symm dif]

end Dogma.SoloGrant

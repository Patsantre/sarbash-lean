import Dogma.RenewalSecurity
set_option autoImplicit false
namespace Dogma.Renewal.Rent

def money := (Cession.Trials.claim 100000).b
def paid : Item Delivery := ⟨7,17,⟨8,0⟩,⟨7,2,3,.money 1,20000⟩⟩
def work : Bond := {money with key:=8,object:=.work 38,units:=1}
def completed : Item Delivery := ⟨18,17,⟨18,20⟩,⟨8,2,3,.work 38,1⟩⟩
def due : Moment := ⟨10,0⟩
def atDay (d : Nat) : Moment := ⟨d,24⟩

def lease (n : Nat) (form agree : Bool) : Pact :=
  let a : Terms := ⟨{money with units:=n},.rent,⟨7,0⟩⟩
  let b : Terms := ⟨work,.labour,⟨19,0⟩⟩
  ⟨a,b,due,⟨2,a,b,due,true,true,due⟩,⟨3,a,b,due,agree,true,due⟩,form,true,false,false⟩
def atSigning (ok yes : Bool) :=
  lease (balance money due [paid]).openAmount ok yes

theorem replaced (r n f y t) :
    renew r (lease n f y) t = true ↔ 0<n ∧ f=true ∧ y=true ∧ due.through t=true := by
  have k : due.through due=true := by rfl
  cases r <;> simp [renew,available,lease,work,agrees,money,Cession.Trials.claim,
      k,another,sufficient,and_assoc,and_left_comm,and_comm]



def taken (a : Bond) (start cut : Moment) (z : Item Delivery) :=
  a.direct z && start.earlier z.time && z.time.through cut && decide (a.units≤z.what.units)

theorem exact (a s t z) :
    taken a s t z=true ↔ Qualifies a z ∧ s.earlier z.time=true ∧
      z.time.through t=true ∧ a.units≤z.what.units := by
  simp only [taken,Bool.and_eq_true,direct_iff,decide_eq_true_eq,and_assoc]

inductive Accrued where | follow | keepClaim
  deriving Repr, DecidableEq
structure SideDebt where
  key : Key
  linkedTo : Option Key
  units : Nat
  deriving Repr, DecidableEq

def left (b : Bond) (changed : Bool) (v : Accrued) (x : SideDebt) :=
  if changed && v== .follow && x.linkedTo==some b.key then 0 else x.units

theorem ancillary (b z v x) (h : 0<x.units) :
    left b z v x=0 ↔ z=true ∧ v=.follow ∧ x.linkedTo=some b.key := by
  have y : x.units≠0 := by omega
  simp [left,y,and_assoc]

def fine : SideDebt := ⟨9,some money.key,6000⟩
def guard : SideDebt := ⟨10,none,11000⟩


def trial (t : Moment) (form keep assents : Bool) :=
  let p := atSigning form assents
  let ok := renew .strict p t
  let now := (balance money t [paid]).openAmount
  let closed := if ok then p.first.b.units else 0
  let present := ok && !taken p.second.b p.effective t completed
  let v := if keep then Accrued.keepClaim else .follow
  [ok.toNat,now-closed,closed,present.toNat,left money ok v fine,left money ok v guard]

theorem endOfDay (d : Nat) (h : 8≤d) (f k a : Bool) :
    trial (atDay d) f k a =
    if 10≤d ∧ f=true ∧ a=true then [1,0,80000,if d<18 then 1 else 0,if k then 6000 else 0,11000]
    else [0,80000,0,0,6000,11000] := by
  have v : renew .strict (atSigning f a) (atDay d)=decide (10≤d ∧ f=true ∧ a=true) := by
    apply Bool.eq_iff_iff.mpr
    rw [atSigning,replaced,decide_eq_true_eq]
    have u : (balance money due [paid]).openAmount=80000 := by rfl
    have time : due.through (atDay d)=true ↔ 10≤d := by rw [Moment.through_iff];simp [due,atDay];omega
    rw [u,time];simp [and_assoc,and_left_comm,and_comm]
  have q : paid.time.through (atDay d)=true := by
    rw [Moment.through_iff];simp [atDay,paid];omega
  have b : (balance money (atDay d) [paid]).openAmount=80000 := by
    simp only [balance,volume,q,true_and];rfl
  have u : taken work due (atDay d) completed=decide (18≤d) := by
    have w : work.direct completed=true := by rfl
    have g : due.earlier completed.time=true := by rfl
    apply Bool.eq_iff_iff.mpr
    simp only [taken,w,g,Bool.and_eq_true,true_and,decide_eq_true_eq,Moment.through_iff]
    change (_ ∧ 1≤1) ↔ _
    simp [completed,atDay];omega
  unfold trial
  have z : (atSigning f a).second.b=work := rfl
  have g : (atSigning f a).effective=due := rfl
  simp only [v,z,g,u,b]
  by_cases p : 10≤d ∧ f=true ∧ a=true
  · by_cases t : d<18 <;> cases k
    all_goals (first | have j := Nat.not_le.mpr t | have j := Nat.le_of_not_gt t)
    all_goals simp only [p,t,j,if_pos,if_neg,decide_True,decide_False] <;> rfl
  · simp only [p,if_neg,decide_False]; rfl

theorem borders :
    trial ⟨10,0⟩ true false true=[1,0,80000,1,0,11000] ∧
    trial ⟨18,19⟩ true true true=[1,0,80000,1,6000,11000] ∧
    trial ⟨18,20⟩ true true true=[1,0,80000,0,6000,11000] ∧
    trial ⟨10,0⟩ false true true=[0,80000,0,0,6000,11000] ∧
    taken work due ⟨18,20⟩ {completed with time:=⟨9,19⟩}=false ∧
    taken work due ⟨18,20⟩ {completed with what:={completed.what with recipient:=6}}=false := by
  repeat' first | apply And.intro | rfl
end Dogma.Renewal.Rent

import Dogma.PluralBounds
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace Dogma.Plural.External
open Active




def current (x : History) (d k : Person) :=
  x.c.atDebt.due.through x.asOf && !late x.c.atDebt d k x.asOf

def fits (x : History) (d k : Person) (m : Nat) (z : Statement) :=
  current x d k && decide (0<m ∧ m≤z.balance) && rightSize x.c m




def satisfied (x : History) (d k : Person) :=
  valid x && (ticks x.c d k).any (fun n => decide (n≤received x (entries x d k)))

theorem sufficient (x d k) : satisfied x d k=true ↔
    Valid x ∧ ∃ n, ticks x.c d k=some n ∧ n≤received x (entries x d k) := by
  cases a : ticks x.c d k <;> simp [satisfied,checked,a,Option.any]

def outsideBalance (x : History) (d k : Person) : Option Nat :=
  if satisfied x d k then some 0 else (account x d k).map Statement.balance

def ready (x : History) (d k : Person) (m : Nat) :=
  current x d k && decide (0<m) && rightSize x.c m

def asking (ok : Bool) (m a b : Nat) : Option Bool :=
  if ok then if m≤a then some true else if b<m then some false else none
  else some false

def ask (x : History) (d k : Person) (m : Nat) :=
  (bounds x d k).bind fun z => asking (ready x d k m) m z.1 z.2

theorem affirmative (x d k m) : ask x d k m=some true ↔
    ready x d k m=true ∧ ∃ a b,bounds x d k=some (a,b) ∧ m≤a := by
  cases e : bounds x d k with
  | none => simp [ask,e]
  | some z =>
    obtain ⟨a,b⟩ := z
    cases u : ready x d k m <;> by_cases t : m≤a <;>
      simp [ask,asking,e,u,t,Option.bind] <;> split <;> simp

theorem negative (x d k m) : ask x d k m=some false ↔
    ∃ a b,bounds x d k=some (a,b) ∧ (ready x d k m=false ∨ b<m) := by
  cases e : bounds x d k with
  | none => simp [ask,e]
  | some z =>
    obtain ⟨a,b⟩ := z
    have g := inOrder _ _ _ _ _ e
    cases u : ready x d k m <;> by_cases t : m≤a <;>
      simp [ask,asking,e,u,t,Option.bind,and_assoc] <;> omega

def Allowed (x : History) (d k : Person) (m : Nat) :=
  x.c.atDebt.due.through x.asOf=true ∧ late x.c.atDebt d k x.asOf=false ∧ 0<m ∧
    (wholeThing (group x.c)=false ∨ m=(file x.c).face*x.c.scale) ∧
    Valid x ∧ ∃ n,ticks x.c d k=some n ∧
      ∀ v,Respects x (entries x d k) v → m+value v (entries x d k)≤n

theorem filed (x d k m) : ask x d k m=some true ↔ Allowed x d k m := by
  simp only [affirmative,Allowed,range]
  constructor
  · rintro ⟨q,_,_,⟨s,n,t,rfl,rfl⟩,y⟩
    simp [ready,current,rightSize,and_assoc] at q
    obtain ⟨u,l,p,r⟩ := q
    refine ⟨u,l,p,r,s,n,t,fun v h => ?_⟩
    have g := upper _ _ _ h
    omega
  · rintro ⟨u,l,p,r,s,n,t,vs⟩
    refine ⟨by simp [ready,current,u,l,p,rightSize,r],_,_,⟨s,n,t,rfl,rfl⟩,?_⟩
    have y := vs _ (canMax _ _)
    omega

theorem fixedLedger (x d k m z) (h : account x d k=some z) :
    ask x d k m=some (fits x d k m z) := by
  have g := exactRange _ _ _ _ h
  simp only [ask,g,Option.bind,asking,ready,fits]
  cases current x d k <;> cases rightSize x.c m <;> by_cases p : 0<m <;> by_cases t : m≤z.balance <;>
    simp [p,t] <;> omega

theorem remaining (x d k m z) (h : account x d k=some z) :
    ask x d k m=some true ↔ current x d k=true ∧ 0<m ∧ m≤z.balance ∧
      (wholeThing (group x.c)=false ∨ m=(file x.c).face*x.c.scale) := by
  simp [fixedLedger _ _ _ _ _ h,fits,rightSize,and_assoc]

theorem closed (x d k z m) (h : account x d k=some z) (u : z.balance=0) :
    ask x d k m=some false := by
  simp [fixedLedger _ _ _ _ _ h,fits,u]
  omega



def jointAsk (x : History) (ds : List Person) (k : Person) (m : Nat) : Option Bool :=
  if fromAll x.c && !ds.isEmpty && Many.distinct ds && ds.all (fun d => (ask x d k m).isSome)
  then some (ds.all (fun d => ask x d k m==some true))
  else none

theorem jointFiled (x ds k m) : jointAsk x ds k m=some true ↔ fromAll x.c=true ∧
    ds≠[] ∧ Many.Distinct ds ∧ ∀ d∈ds,Allowed x d k m := by
  have e : (!ds.isEmpty)=true ↔ ds≠[] := by cases ds <;> simp [List.isEmpty]
  have a (d) (v : Allowed x d k m) : (ask x d k m).isSome=true := by
    rw [(filed ..).mpr v]; rfl
  unfold jointAsk
  split
  · next ok =>
    simp only [Bool.and_eq_true,e,Many.distinct_iff,List.all_eq_true] at ok
    obtain ⟨⟨⟨b,c⟩,s⟩,_⟩ := ok
    simp [b,c,s,List.all_eq_true,filed]
  · next bad =>
    simp only [Bool.and_eq_true,e,Many.distinct_iff,List.all_eq_true] at bad
    constructor
    · intro v;cases v
    · exact fun ⟨u,h,j,t⟩ => False.elim (bad ⟨⟨⟨u,h⟩,j⟩,fun d r => a d (t d r)⟩)

theorem commonCap (x ds k m d z) (p : fromAll x.c=true) (a : ds≠[])
    (u : Many.Distinct ds) (q : about x.c d k=true) (r : account x d k=some z)
    (targets : ∀ i∈ds,about x.c i k=true) :
    jointAsk x ds k m=some true ↔ (∀ i∈ds,current x i k=true) ∧ 0<m ∧ m≤z.balance ∧
      (wholeThing (group x.c)=false ∨ m=(file x.c).face*x.c.scale) := by
  have s (i) (e : i∈ds) := (remaining x i k m z ((payerSide x d i k p q (targets i e)).2.symm.trans r))
  rw [jointFiled]
  simp only [←filed]
  constructor
  · rintro ⟨_,_,_,h⟩
    cases ds with
    | nil => contradiction
    | cons i is =>
      exact ⟨fun j b => ((s j b).mp (h j b)).1,((s i (by simp)).mp (h i (by simp))).2⟩
  · exact fun ⟨w,t⟩ => ⟨p,a,u,fun i b => (s i b).mpr ⟨w i b,t⟩⟩

def nextPayee (x : History) (d : Person) :=
  if known x d x.asOf then some (address x d (after x.asOf))
  else Window.same (point x d x.asOf) x.priority (letters x) (messages x) Window.named

def addressNow (x : History) (d k : Person) : Option Address :=
  (bounds x d k).bind fun z =>
    if toAll x.c && decide (0<z.1) then nextPayee x d else none

theorem availableTarget (x d k u) : addressNow x d k=some u ↔
    toAll x.c=true ∧ (∃ a b,bounds x d k=some (a,b) ∧ 0<a) ∧ nextPayee x d=some u := by
  cases h : bounds x d k with
  | none => simp [addressNow,h]
  | some z =>
    obtain ⟨a,b⟩ := z
    cases u : toAll x.c <;> by_cases t : 0<a <;> simp [addressNow,h,t,u,Option.bind,and_assoc]

theorem freeNow (x d k) : addressNow x d k=some .choice ↔
    toAll x.c=true ∧ (∃ a b,bounds x d k=some (a,b) ∧ 0<a) ∧
    ((known x d x.asOf=true ∧ ∀ p∈x.letters,relevant x p=true →
       ∀ r,DemandTime.stamp x.clock p.notice=some r →
        live x.c.atDebt d (after x.asOf) (Mail.dated p r)=false) ∨
     (known x d x.asOf=false ∧ ∀ ys,Window.Allow (point x d x.asOf) (letters x) ys →
       Window.toWhom (point x d x.asOf) x.priority (messages x++ys)=.choice)) := by
  cases h : known x d x.asOf <;> simp [availableTarget,nextPayee,h,Window.fixedAddress,freeBefore]

end Dogma.Plural.External

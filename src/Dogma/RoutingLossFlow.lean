import Dogma.RequestCut




set_option autoImplicit false
namespace Dogma.RoutingLoss
open Recipient
abbrev Pay := Item Delivery
abbrev Origin := Pay → Option Pay



def fromHolder (x y : Pay) : Pay :=
  {x with what:={x.what with recipient:=y.what.giver}}

def select (o : Origin) (f : File) (x : Pay) (t : Moment) (y : Pay) :=
  o y == some x && sentOut f (fromHolder x y) y t

def Leg (o : Origin) (f : File) (x : Pay) (t : Moment) (y : Pay) : Prop :=
  o y = some x ∧ Spent f (fromHolder x y) y t

theorem select_iff (o f x t y) : select o f x t y = true ↔ Leg o f x t y := by
  simp [select,Leg,sent_iff]

theorem attributes (o f x t y) : Leg o f x t y ↔
    o y = some x ∧ y.time.through t = true ∧ y.what.giver ≠ y.what.recipient ∧
    y.deal = f.bond.deal ∧ y.what.forKey = x.uid ∧ f.bond.conduct = .doAct ∧
    f.bond.object = y.what.object ∧ 0 < y.what.units := by
  simp [Leg,Spent,Qualifies,onwards,fromHolder,Owes,and_assoc]



structure Position where
  cash : Person → Nat
  reached : Nat

def opening (x : Pay) : Position :=
  ⟨fun p => if p=x.what.recipient then x.what.units else 0,0⟩

def Exchange (f : File) (y : Pay) (a b : Position) : Prop :=
  (∀ p, b.cash p + (if p=y.what.giver then y.what.units else 0) =
    a.cash p + (if p=y.what.recipient then (if arrives f y then 0 else y.what.units) else 0)) ∧
  (Attained f y → b.reached = a.reached + y.what.units) ∧
  (¬Attained f y → b.reached = a.reached)

inductive Travels (o : Origin) (f : File) (x : Pay) (t : Moment) :
    Position → List Pay → Position → Prop
  | nil {a} : Travels o f x t a [] a
  | skip {a b y ys} (outside : ¬Leg o f x t y) (tail : Travels o f x t a ys b) :
      Travels o f x t a (y::ys) b
  | move {a b c y ys} (inside : Leg o f x t y) (funded : y.what.units ≤ a.cash y.what.giver)
      (change : Exchange f y a b) (tail : Travels o f x t b ys c) :
      Travels o f x t a (y::ys) c



abbrev Cash := List (Person × Nat)
def held (p : Person) : Cash → Nat
  | [] => 0
  | (q,n)::cs => (if p=q then n else 0) + held p cs

def mass : Cash → Nat
  | [] => 0
  | (_,n)::cs => n + mass cs

def without (p : Person) : Cash → Cash
  | [] => []
  | (q,n)::cs => if p=q then without p cs else (q,n)::without p cs

theorem remove_mass (p cs) : mass (without p cs) + held p cs = mass cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    obtain ⟨q,n⟩ := a
    by_cases h : p=q <;> simp [mass,held,without,h] at ih ⊢ <;> omega

theorem remove_held (p q cs) :
    held p (without q cs) = if p=q then 0 else held p cs := by
  induction cs with
  | nil => simp [held]
  | cons a cs ih =>
    obtain ⟨k,n⟩ := a
    by_cases h : q=k <;> by_cases g : p=q <;> simp_all [held,without]

structure State where
  cash : Cash
  reached : Nat
  deriving Repr, DecidableEq

def State.view (s : State) : Position := ⟨fun p => held p s.cash,s.reached⟩
def State.total (s : State) := mass s.cash + s.reached
def start (x : Pay) : State := ⟨[(x.what.recipient,x.what.units)],0⟩

theorem start_view (x) : (start x).view = opening x := by
  simp [start,State.view,opening,held]

def advance (f : File) (y : Pay) (s : State) : State :=
  let w := y.what
  let cs := (w.giver,held w.giver s.cash - w.units)::without w.giver s.cash
  if arrives f y then ⟨cs,s.reached + w.units⟩ else ⟨(w.recipient,w.units)::cs,s.reached⟩

theorem advance_total (f y s) (ok : y.what.units ≤ held y.what.giver s.cash) :
    (advance f y s).total = s.total ∧ s.reached ≤ (advance f y s).reached := by
  have h := remove_mass y.what.giver s.cash
  cases e : arrives f y <;> simp [advance,e,State.total,mass] <;> omega

theorem advance_exchange (f y s) (ok : y.what.units ≤ held y.what.giver s.cash) :
    Exchange f y s.view (advance f y s).view := by
  unfold Exchange
  refine ⟨fun p => ?_,?_,?_⟩
  · by_cases a : p=y.what.giver
    · subst p
      cases e : arrives f y <;> by_cases b : y.what.giver=y.what.recipient <;>
        simp [advance,State.view,held,remove_held,e,b] at ok ⊢ <;> omega
    · cases e : arrives f y <;> by_cases b : p=y.what.recipient <;>
        simp only [advance,State.view,held,remove_held,e,if_neg a] <;> simp [b] <;> omega
  · intro h
    simp [advance,State.view,(arrives_iff ..).mpr h]
  · intro h
    simp [advance,State.view,arrives_iff,h]

theorem exchange_unique (f y a b c) (u : Exchange f y a b) (v : Exchange f y a c) :
    b=c := by
  have cash : b.cash=c.cash := funext fun p =>
    Nat.add_right_cancel ((u.1 p).trans (v.1 p).symm)
  have paid : b.reached=c.reached := by
    by_cases h : Attained f y
    · exact (u.2.1 h).trans (v.2.1 h).symm
    · exact (u.2.2 h).trans (v.2.2 h).symm
  cases b; cases c; congr

def run (o : Origin) (f : File) (x : Pay) (t : Moment) : List Pay → State → Option State
  | [], s => some s
  | y::ys, s =>
    if select o f x t y then
      if y.what.units ≤ held y.what.giver s.cash then run o f x t ys (advance f y s)
      else none
    else run o f x t ys s

theorem run_iff (o f x t ys s z) :
    (∃ r, run o f x t ys s=some r ∧ r.view=z) ↔ Travels o f x t s.view ys z := by
  induction ys generalizing s with
  | nil =>
    constructor
    · rintro ⟨r,h,rfl⟩
      cases Option.some.inj h
      exact .nil
    · intro h; cases h; exact ⟨_,rfl,rfl⟩
  | cons y ys ih =>
    rw [run]
    constructor
    · split
      · next l =>
        split
        · next ok => exact fun g => .move ((select_iff ..).mp l) ok (advance_exchange f y s ok) ((ih _).mp g)
        · simp
      · next l => exact fun g => .skip (mt (select_iff ..).mpr l) ((ih s).mp g)
    · intro h
      cases h with
      | skip no tail => rw [if_neg (mt (select_iff ..).mp no)]; exact (ih s).mpr tail
      | move yes ok step tail =>
        change y.what.units ≤ held y.what.giver s.cash at ok
        rw [if_pos ((select_iff ..).mpr yes),if_pos ok]
        rw [← exchange_unique _ _ _ _ _ (advance_exchange f y s ok) step] at tail
        exact (ih _).mpr tail

theorem conserved (o f x t ys s r) (h : run o f x t ys s=some r) :
    r.total=s.total ∧ s.reached ≤ r.reached := by
  induction ys generalizing s with
  | nil => cases Option.some.inj h; exact ⟨rfl,Nat.le_refl _⟩
  | cons y ys ih =>
    rw [run] at h
    split at h
    · split at h
      · next ok =>
        obtain ⟨g,q⟩ := advance_total f y s ok
        obtain ⟨a,b⟩ := ih _ h
        exact ⟨a.trans g,Nat.le_trans q b⟩
      · contradiction
    · exact ih _ h

theorem stock (o f x t ys r) (h : run o f x t ys (start x)=some r) :
    mass r.cash + r.reached = x.what.units :=
  (conserved _ _ _ _ _ _ _ h).1

theorem noOverdraft (o f x t ys s y) (yes : Leg o f x t y)
    (large : held y.what.giver s.cash < y.what.units) :
    run o f x t (y::ys) s=none := by
  rw [run,if_pos ((select_iff ..).mpr yes),if_neg (Nat.not_le.mpr large)]

theorem sender (f y s) (diff : y.what.giver ≠ y.what.recipient)
    (ok : y.what.units ≤ held y.what.giver s.cash) :
    held y.what.giver (advance f y s).cash + y.what.units = held y.what.giver s.cash := by
  simpa [State.view,diff] using (advance_exchange f y s ok).1 y.what.giver


theorem splitRun (o f x t us vs s r) :
    run o f x t (us++vs) s=some r ↔
    ∃ a, run o f x t us s=some a ∧ run o f x t vs a=some r := by
  induction us generalizing s with
  | nil => simp [run]
  | cons y ys ih =>
    rw [List.cons_append,run,run]
    split
    · split
      · exact ih _
      · simp
    · exact ih _

theorem prefixFunds (o f x t us vs y r)
    (h : run o f x t (us++y::vs) (start x)=some r) (l : Leg o f x t y) :
    ∃ a, run o f x t us (start x)=some a ∧ mass a.cash + a.reached = x.what.units ∧
      y.what.units ≤ held y.what.giver a.cash ∧
      held y.what.giver (advance f y a).cash + y.what.units = held y.what.giver a.cash := by
  obtain ⟨a,u,v⟩ := (splitRun ..).mp h
  have enough : y.what.units ≤ held y.what.giver a.cash := by
    apply Nat.le_of_not_lt
    intro bad
    rw [noOverdraft _ _ _ _ _ _ _ l bad] at v
    contradiction
  exact ⟨a,u,stock _ _ _ _ _ _ u,enough,sender _ _ _ l.2.2.1 enough⟩

theorem invisible (o f x t ys s) (later : ∀ y∈ys, y.time.through t ≠ true) :
    run o f x t ys s=some s := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have no : ¬Leg o f x t y := fun h => later y (List.mem_cons_self ..) h.2.1
    rw [run,if_neg (mt (select_iff ..).mp no)]
    exact ih (fun z hz => later z (List.mem_cons_of_mem _ hz))



theorem earlier (o f x m t ys s r) (mt : m.through t=true)
    (ordered : Trace.Admissible ys) (h : run o f x t ys s=some r) :
    ∃ a, run o f x m ys s=some a ∧ a.reached ≤ r.reached := by
  induction ordered generalizing s with
  | nil => exact ⟨s,rfl,(conserved _ _ _ _ _ _ _ h).2⟩
  | cons y ys _ sep ih =>
    by_cases ym : y.time.through m=true
    · have yt : y.time.through t=true := by
        simp only [Moment.through_iff] at ym mt ⊢
        omega
      have same : select o f x m y=select o f x t y := by
        simp [select,sentOut,ym,yt]
      rw [run] at h
      rw [run,same]
      split at h
      · next yes =>
        rw [if_pos yes]
        split at h
        · next ok => rw [if_pos ok]; exact ih _ h
        · contradiction
      · next no => rw [if_neg no]; exact ih _ h
    · refine ⟨s,invisible _ _ _ _ _ _ ?_,(conserved _ _ _ _ _ _ _ h).2⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|inTail
      · exact ym
      · have yz := (sep z inTail).2
        simp only [Ne,Moment.through_iff] at ym ⊢
        omega



def totalOf (o : Origin) (f : File) (x : Pay) (t : Moment) (take : Pay → Nat) :
    List Pay → Nat
  | [] => 0
  | y::ys => (if select o f x t y then take y else 0) + totalOf o f x t take ys

def debit (p : Person) (y : Pay) := if p=y.what.giver then y.what.units else 0
def credit (f : File) (p : Person) (y : Pay) :=
  if p=y.what.recipient then (if arrives f y then 0 else y.what.units) else 0
def delivered (f : File) (y : Pay) := if arrives f y then y.what.units else 0


theorem movement (o f x t a ys b) (h : Travels o f x t a ys b) :
    b.reached = a.reached + totalOf o f x t (delivered f) ys ∧
    ∀ p, b.cash p + totalOf o f x t (debit p) ys =
         a.cash p + totalOf o f x t (credit f p) ys := by
  induction h with
  | nil => simp [totalOf]
  | skip no _ ih => simpa [totalOf,select_iff,no] using ih
  | @move a b c y ys l _ ex _ ih =>
    simp only [totalOf,if_pos ((select_iff ..).mpr l)]
    constructor
    · have transfer : b.reached=a.reached+delivered f y := by
        by_cases h : Attained f y
        · simpa [delivered,arrives_iff,h] using ex.2.1 h
        · simpa [delivered,arrives_iff,h] using ex.2.2 h
      rw [ih.1,transfer,Nat.add_assoc]
    · intro p
      have step : b.cash p + debit p y = a.cash p + credit f p y := ex.1 p
      have tail := ih.2 p
      omega

theorem finalFunds (o f x t ys r) (ok : run o f x t ys (start x)=some r) :
    r.reached = totalOf o f x t (delivered f) ys ∧
    ∀ p, held p r.cash + totalOf o f x t (debit p) ys =
         (opening x).cash p + totalOf o f x t (credit f p) ys := by
  have h := (run_iff o f x t ys (start x) r.view).mp ⟨r,ok,rfl⟩
  rw [start_view] at h
  obtain ⟨e,u⟩ := movement _ _ _ _ _ _ _ h
  exact ⟨by simpa [opening,State.view] using e,u⟩

theorem firstFailure (o f x t ys s) (bad : run o f x t ys s=none) :
    ∃ us y vs a, ys=us++y::vs ∧ run o f x t us s=some a ∧ Leg o f x t y ∧
      held y.what.giver a.cash < y.what.units := by
  induction ys generalizing s with
  | nil => cases bad
  | cons y ys ih =>
    rw [run] at bad
    split at bad
    · next yes =>
      split at bad
      · next ok =>
        obtain ⟨us,z,vs,a,e,u,h,k⟩ := ih _ bad
        exact ⟨y::us,z,vs,a,by rw [List.cons_append,e],
          by rw [run,if_pos yes,if_pos ok,u],h,k⟩
      · next large =>
        exact ⟨[],y,ys,s,rfl,rfl,(select_iff ..).mp yes,Nat.lt_of_not_le large⟩
    · next no =>
      obtain ⟨us,z,vs,a,e,u,h,k⟩ := ih _ bad
      exact ⟨y::us,z,vs,a,by rw [List.cons_append,e],by rw [run,if_neg no,u],h,k⟩

def Covered (o : Origin) (f : File) (x : Pay) (t : Moment) (ys : List Pay) :=
  ∀ us y vs, ys=us++y::vs → Leg o f x t y →
    totalOf o f x t (debit y.what.giver) us + y.what.units ≤
    (opening x).cash y.what.giver + totalOf o f x t (credit f y.what.giver) us



theorem covered_iff (o f x t ys) :
    (∃ r, run o f x t ys (start x)=some r) ↔ Covered o f x t ys := by
  constructor
  · rintro ⟨r,h⟩ us y vs rfl leg
    obtain ⟨a,u,_,enough,_⟩ := prefixFunds _ _ _ _ _ _ _ _ h leg
    rw [← (finalFunds _ _ _ _ _ _ u).2 y.what.giver]
    omega
  · intro h
    cases e : run o f x t ys (start x) with
    | some r => exact ⟨r,rfl⟩
    | none =>
      obtain ⟨us,y,vs,a,g,u,l,bad⟩ := firstFailure _ _ _ _ _ _ e
      have enough := h us y vs g l
      rw [← (finalFunds _ _ _ _ _ _ u).2 y.what.giver] at enough
      omega

end Dogma.RoutingLoss

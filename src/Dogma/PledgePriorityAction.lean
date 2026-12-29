import Dogma.PledgePriorityTitle




set_option autoImplicit false
namespace Dogma.Personal.Transfer.Collateral.Priority




inductive Choice where
  | parallel
  | reserve (untilTime : Moment)
  | stay (untilTime : Moment)
  deriving Repr, DecidableEq

structure Filing where
  target : Target
  claim : Demand
  choice : Choice
  deriving Repr, DecidableEq

abbrev Act := Item Filing

def endOK (a : Act) : Bool :=
  match a.what.choice with
  | .parallel => true
  | .reserve t | .stay t => a.time.earlier t



def fits (f : File) (a : Act) (p : Position) : Bool :=
  a.uid != f.base.payment.paid.delivery.uid &&
  a.deal == p.title.successor.deal && a.what.target == f.target &&
  p.title.date.earlier a.time && p.title.terms.due.through a.time &&
  a.time.through f.base.cut && endOK a &&
  ({p.title.successor with units := a.what.claim.quantity}).matches a.what.claim &&
  decide (0 < a.what.claim.quantity ∧ a.what.claim.quantity ≤ p.share.fresh)

def Exercise (f : File) (a : Act) (p : Position) : Prop :=
  Acquired f p ∧
  a.uid ≠ f.base.payment.paid.delivery.uid ∧
  a.deal = p.title.successor.deal ∧ a.what.target = f.target ∧
  p.title.date.earlier a.time = true ∧ p.title.terms.due.through a.time = true ∧
  a.time.through f.base.cut = true ∧
  (∀ t, a.what.choice = .reserve t ∨ a.what.choice = .stay t → a.time.earlier t = true) ∧
  {p.title.successor with units := a.what.claim.quantity}.answer = a.what.claim ∧
  0 < a.what.claim.quantity ∧ a.what.claim.quantity ≤ p.share.fresh

def exercises (f : File) (a : Act) := (positions f).filter (fits f a)

theorem exercises_iff (f : File) (a : Act) (p : Position) :
    p ∈ exercises f a ↔ Exercise f a p := by
  have h : endOK a = true ↔
      ∀ t, a.what.choice = .reserve t ∨ a.what.choice = .stay t → a.time.earlier t = true := by
    cases k : a.what.choice <;> simp [endOK,k]
  simp [exercises,List.mem_filter,fits,Exercise,positions_iff,h,exact_request,and_assoc]

theorem originalDebt {f : File} {a : Act} {p : Position} (h : p ∈ exercises f a) :
    a.what.target.debt = f.base.payment.primary.b.key ∧
    a.what.claim.byWhom = f.base.payment.i.surety ∧
    a.what.claim.against = f.base.payment.primary.b.debtor ∧
    a.what.claim.quantity ≤ f.base.payment.paid.attributed ∧
    f.base.payment.move.date.earlier a.time = true := by
  obtain ⟨hp,_,_,same,t,_,_,_,d,_,hi⟩ := (exercises_iff ..).mp h
  obtain ⟨k,n,_,date,_,_,max,_⟩ := balances ((positions_iff ..).mpr hp)
  have law := (Papers.convey_iff ..).mp hp.1
  obtain ⟨_,_,who,key,_⟩ := held _ _ _ ((title ..).mpr law.2.2)
  have ident := hp.2.2.2.2.1.2.1
  have byP := congrArg Demand.byWhom d
  have vsD := congrArg Demand.against d
  exact ⟨same ▸ ident.symm.trans key, byP.symm.trans k, vsD.symm.trans who,
    n ▸ Nat.le_trans hi max, date ▸ t⟩




def locked (f : File) (a : Act) : Nat :=
  match a.what.choice with
  | .parallel => 0
  | .reserve t => if f.base.cut.earlier t then min f.pool a.what.claim.quantity else 0
  | .stay t => if f.base.cut.earlier t then f.pool else 0

structure Access where
  alone : Nat
  still : Nat
  deriving Repr, DecidableEq

def Access.loss (x : Access) := x.alone - x.still

def access (f : File) (a : Act) (p : Position) : Access :=
  ⟨min f.pool p.share.old, min (f.pool - locked f a) p.share.old⟩



def Reach (f : File) (a : Act) (p : Position) (n : Nat) : Prop :=
  n ≤ p.share.old ∧ n ≤ f.pool ∧
  (∀ t, a.what.choice = .reserve t → f.base.cut.earlier t = true →
      0 < n → n + a.what.claim.quantity ≤ f.pool) ∧
  (∀ t, a.what.choice = .stay t → f.base.cut.earlier t = true → n = 0)

def ComparisonAt (f : File) (a : Act) (p : Position) (x : Access) : Prop :=
  (∀ n, n ≤ x.alone ↔ n ≤ p.share.old ∧ n ≤ f.pool) ∧
  (∀ n, n ≤ x.still ↔ Reach f a p n)

theorem reachable (f : File) (a : Act) (p : Position) (n : Nat) :
    n ≤ (access f a p).still ↔ Reach f a p n := by
  cases k : a.what.choice with
  | parallel => simp [access,locked,k,Reach]; omega
  | reserve t | stay t =>
    cases h : f.base.cut.earlier t <;> simp [access,locked,k,Reach,h] <;> omega

theorem access_iff (f : File) (a : Act) (p : Position) (x : Access) :
    access f a p = x ↔ ComparisonAt f a p x := by
  have h : ComparisonAt f a p (access f a p) :=
    ⟨fun n => by simp only [access]; omega, reachable f a p⟩
  constructor
  · rintro rfl; exact h
  intro g
  have left := Nat.le_antisymm ((g.1 _).mpr ((h.1 _).mp (Nat.le_refl _)))
    ((h.1 _).mpr ((g.1 _).mp (Nat.le_refl _)))
  have right := Nat.le_antisymm ((g.2 _).mpr ((h.2 _).mp (Nat.le_refl _)))
    ((h.2 _).mpr ((g.2 _).mp (Nat.le_refl _)))
  cases x
  exact (Access.mk.injEq ..).mpr ⟨left,right⟩



def Impeded (f : File) (a : Act) (p : Position) : Prop :=
  ∃ n, 0 < n ∧ n ≤ p.share.old ∧ n ≤ f.pool ∧ ¬ Reach f a p n

theorem loss_iff (f : File) (a : Act) (p : Position) :
    0 < (access f a p).loss ↔ Impeded f a p := by
  obtain ⟨old,now⟩ := (access_iff f a p _).mp rfl
  unfold Access.loss Impeded
  constructor
  · intro h
    have b := (old _).mp (Nat.le_refl _)
    exact ⟨_,by omega,b.1,b.2,fun r => by have := (now _).mpr r; omega⟩
  · rintro ⟨n,_,x,y,h⟩
    have u := (old n).mpr ⟨x,y⟩
    have v := mt (now n).mp h
    omega

theorem threshold (f : File) (a : Act) (p : Position) :
    Impeded f a p ↔ 0 < p.share.old ∧ 0 < f.pool ∧
      (match a.what.choice with
       | .parallel => False
       | .stay t => f.base.cut.earlier t = true
       | .reserve t => f.base.cut.earlier t = true ∧
          f.pool < p.share.old + a.what.claim.quantity ∧ 0 < a.what.claim.quantity) := by
  rw [← loss_iff]
  cases k : a.what.choice with
  | parallel => simp [Access.loss,access,locked,k]
  | reserve t | stay t =>
    cases h : f.base.cut.earlier t <;>
      simp [Access.loss,access,locked,k,h,and_assoc] <;> omega

def obstacles (f : File) (a : Act) :=
  (exercises f a).filter fun p => decide (0 < (access f a p).loss)

theorem obstacles_iff (f : File) (a : Act) (p : Position) :
    p ∈ obstacles f a ↔ Exercise f a p ∧ Impeded f a p := by
  simp [obstacles,List.mem_filter,exercises_iff,loss_iff]

theorem limits {f : File} {a : Act} {p : Position} (h : p ∈ exercises f a) :
    let x := access f a p
    x.still + x.loss = x.alone ∧ x.alone ≤ p.title.held ∧
    x.loss ≤ locked f a ∧ locked f a ≤ f.pool ∧
    ((∀ t, a.what.choice ≠ .stay t) → x.loss ≤ a.what.claim.quantity) := by
  have b := (balances (List.mem_filter.mp h).1).2.2.2.2.1
  cases k : a.what.choice <;>
    simp [access,Access.loss,locked,k] <;> (repeat' split) <;> omega



theorem otherAccess (f : File) (a : Act) (p : Position) (x y : Competition.Award)
    (_kind : f.paper.kind = .guaranty) (v : Rank.FreeRule)
    (before : x ∈ Rank.field v .security ⟨p.share.old,p.share.fresh⟩ f.pool)
    (later : y ∈ Rank.field v .security ⟨p.share.old,p.share.fresh⟩ (f.pool - locked f a)) :
    access f a p = ⟨x.old,y.old⟩ := by
  rw [← (Rank.nonharm ..).mp before, ← (Rank.nonharm ..).mp later]
  simp [access,Competition.first,Nat.min_comm]



structure Plan where
  deal : Deal
  time : Moment
  target : Target
  claim : Demand
  deriving Repr, DecidableEq

def planFor (f : File) (n : Nat) : Plan :=
  let debt := f.base.payment.primary.b
  ⟨debt.deal, f.base.cut, f.target, {debt with units := n}.answer⟩

def obstructed (f : File) (a : Act) (k : Plan) :=
  (exercises f a).filter fun p =>
    let n := k.claim.quantity
    let x := access f a p
    k == planFor f n && decide (n ≤ x.alone ∧ x.still < n)

theorem obstructed_iff (f : File) (a : Act) (k : Plan) (p : Position) :
    p ∈ obstructed f a k ↔ Exercise f a p ∧
      k = planFor f k.claim.quantity ∧ k.claim.quantity ≤ p.share.old ∧
      k.claim.quantity ≤ f.pool ∧ ¬ Reach f a p k.claim.quantity := by
  obtain ⟨old,now⟩ := (access_iff f a p _).mp rfl
  simp only [obstructed,List.mem_filter,exercises_iff,Bool.and_eq_true,beq_iff_eq,
    decide_eq_true_eq,old,← now,and_assoc,Nat.not_le]

theorem concrete_iff (f : File) (a : Act) (p : Position) :
    p ∈ obstacles f a ↔ ∃ k, p ∈ obstructed f a k := by
  rw [obstacles_iff]
  constructor
  · rintro ⟨m,n,_,b,c,d⟩
    exact ⟨planFor f n,(obstructed_iff ..).mpr ⟨m,rfl,b,c,d⟩⟩
  · rintro ⟨k,h⟩
    obtain ⟨m,_,b,c,d⟩ := (obstructed_iff ..).mp h
    have lt := mt (reachable f a p _).mp d
    exact ⟨m,k.claim.quantity,by omega,b,c,d⟩




theorem reserveResidual {f : File} {a : Act} {p : Position} {t : Moment}
    (h : p ∈ exercises f a) (_kind : f.paper.kind = .guaranty)
    (choice : a.what.choice = .reserve t) (active : f.base.cut.earlier t = true)
    (v : Rank.FreeRule) (x : Competition.Award)
    (old : x ∈ Rank.field v .security ⟨p.share.old,p.share.fresh⟩ f.pool) :
    (access f a p).loss + min a.what.claim.quantity x.fresh =
      min f.pool a.what.claim.quantity ∧
    (p ∈ obstacles f a ↔ x.fresh < min f.pool a.what.claim.quantity) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hi⟩ := (exercises_iff ..).mp h
  rw [obstacles,List.mem_filter,decide_eq_true_eq,← (Rank.nonharm ..).mp old]
  simp only [h,true_and,access,Access.loss,locked,choice,active,if_true,Competition.first]
  omega

end Dogma.Personal.Transfer.Collateral.Priority

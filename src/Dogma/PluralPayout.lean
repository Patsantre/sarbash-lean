import Dogma.PluralPayoutLedger




set_option autoImplicit false
set_option maxHeartbeats 4000000

namespace Dogma.Plural.Payout
open External External.Schedule BurdenSeveral BurdenSeveral.Portions ShareBack Contract
open External.Schedule.Expense (Request duty names size othersDue unit together)



def separateRows (r : Request) :=
  r.internal.all fun e => !e.time.through r.x.asOf ||
    (decide (e.uid ∉ External.ids r.x) && (Passive.event (origin r).b e).isNone)

def Separate (r : Request) :=
  ∀ e∈r.internal,e.time.through r.x.asOf=true →
    e.uid ∉ External.ids r.x ∧ Passive.event (origin r).b e=none

theorem separate_iff (r) : separateRows r=true ↔ Separate r := by
  simp only [separateRows,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',decide_eq_true_eq,Separate]
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  cases e.time.through r.x.asOf <;> cases Passive.event (origin r).b e <;> simp

def ready (r : Request) (l : Ledger) :=
  l.used==size r && Foreign.money (duty r).object && r.expense==.yes && r.full==.yes &&
    Trace.ordered r.internal && r.internal.all (fun e => !insideTransfer (duty r) r.x.asOf e) &&
    separateRows r

structure Grounds (r : Request) : Prop where
  paid : Expense.Paid r ∨ AllPaid r
  money : ∃ k,(duty r).object=.money k
  cost : r.expense=.yes
  full : r.full=.yes
  ordered : Trace.Admissible r.internal
  first : ∀ e∈r.internal,insideTransfer (duty r) r.x.asOf e=false
  separate : Separate r

theorem ready_iff {r l} (a : ledger r=some l) :
    ready r l=true ↔ Grounds r := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq,paid_iff a,Foreign.money_iff,
    Trace.ordered_iff,List.all_eq_true,Bool.not_eq_true',separate_iff,and_assoc]
  exact ⟨fun ⟨p,m,c,f,o,i,s⟩ => ⟨p,m,c,f,o,i,s⟩,
    fun g => ⟨g.paid,g.money,g.cost,g.full,g.ordered,g.first,g.separate⟩⟩

def firstText (r : Request) :=
  (r.signatures.find? (fun a => Expense.active r a.deed)).map Acceptance.deed

theorem noText (r) : firstText r=none ↔ ∀ d,¬ Expense.Applies r d := by
  have missing (xs : List Acceptance) :
      (xs.find? (fun a => Expense.active r a.deed)).map Acceptance.deed=none ↔
      ∀ a∈xs,¬ Expense.Applies r a.deed := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      cases u : Expense.active r a.deed <;> simp [List.find?_cons,u,←Expense.applicable] at ih ⊢
      exact ih
  rw [firstText,missing]
  constructor
  · intro h d m
    obtain ⟨a,i,e⟩ := Expense.signed _ _ m
    exact h a i (e.symm ▸ m)
  exact fun h a _ => h a.deed

theorem selected {r d} (s : Expense.Sole r d) : firstText r=some d := by
  have ok (xs : List Acceptance) (a : Acceptance)
      (h : xs.find? (fun u => Expense.active r u.deed)=some a) : Expense.Applies r a.deed := by
    induction xs with
    | nil => cases h
    | cons u xs ih =>
      rw [List.find?_cons] at h
      split at h
      · rename_i g
        cases h
        exact (Expense.applicable ..).mp g
      exact ih h
  cases h : r.signatures.find? (fun u => Expense.active r u.deed) with
  | none =>
    have e : firstText r=none := by rw [firstText,h]; rfl
    exact ((noText r).mp e d s.1).elim
  | some a => simp [firstText,h,s.2.2.2 _ (ok _ _ h)]

def shares (r : Request) : Fraction.Cash.Statement := ⟨unit r,othersDue r,unit r,together r⟩

inductive Award where
  | ordinary (parts : Fraction.Cash.Statement)
  | agreed (text : Deed) (terms : ShareBack.Result)
  deriving Repr, DecidableEq

def settle (r : Request) (l : Ledger) : Option Award :=
  if ready r l then
    match firstText r with
    | none => some (.ordinary (shares r))
    | some d =>
      if Expense.sole r d then
        (usually (duty r) r.payer (.set (accord d r.signatures))).map (Award.agreed d)
      else none
  else none

structure Answer where
  external : Ledger
  internal : Option Award
  deriving Repr, DecidableEq

def run (r : Request) := (ledger r).map fun l => Answer.mk l (settle r l)
def award (r : Request) := (run r).bind Answer.internal

def Allowed (r : Request) : Award → Prop
  | .ordinary s => (∀ d,¬ Expense.Applies r d) ∧ s=shares r
  | .agreed d z => Expense.Sole r d ∧ usually (duty r) r.payer (.set (accord d r.signatures))=some z

theorem settle_iff {r l} (a : ledger r=some l) (u) :
    settle r l=some u ↔ Grounds r ∧ Allowed r u := by
  by_cases g : ready r l=true
  · rw [and_iff_right ((ready_iff a).mp g)]
    simp only [settle,g,if_true]
    cases e : firstText r with
    | none =>
      have no := (noText ..).mp e
      cases u with
      | ordinary s => simp [Allowed,no,eq_comm]
      | agreed d z => simp [Allowed,Expense.Sole,no d]
    | some d =>
      have unique (t) (h : Expense.Sole r t) : d=t := Option.some.inj (e.symm.trans (selected h))
      cases u with
      | ordinary s =>
        have m : ¬ ∀ t,¬ Expense.Applies r t := fun k => by rw [(noText ..).mpr k] at e; cases e
        cases h : Expense.sole r d <;> simp [Allowed,h,m,Option.map_eq_some']
      | agreed t z =>
        by_cases k : d=t
        · subst t
          cases h : Expense.sole r d <;> simp [Allowed,←Expense.unique,h,Option.map_eq_some']
        have b : ¬ Expense.Sole r t := fun c => k (unique _ c)
        cases h : Expense.sole r d <;> simp [Allowed,h,b,Option.map_eq_some',k]
  simp [settle,g,←ready_iff a]

theorem award_iff (r u) : award r=some u ↔ Grounds r ∧ Allowed r u := by
  cases a : ledger r with
  | none =>
    have b : ¬ Grounds r := fun h => by rw [(payment_iff ..).mpr h.paid] at a; cases a
    simp [award,run,a,b]
  | some l => exact (show award r=settle r l by simp [award,run,a]) ▸ settle_iff a u

theorem run_iff (r l v) : run r=some ⟨l,v⟩ ↔
    (Scope r ∧ ∀ z,World r.x z → snapshot r z=l) ∧
    ∀ u,v=some u ↔ Grounds r ∧ Allowed r u := by
  rw [←ledger_iff]
  constructor
  · intro h
    obtain ⟨b,k,t⟩ := Option.map_eq_some.mp h
    cases t
    exact ⟨k,settle_iff k⟩
  rintro ⟨a,b⟩
  have eq : settle r l=v := by
    cases e : settle r l with
    | none =>
      cases q : v with
      | none => rfl
      | some u => rw [(settle_iff a u).mpr ((b u).mp q)] at e; cases e
    | some u => exact ((b u).mpr ((settle_iff a u).mp e)).symm
  simp [run,a,eq]

def cash (r : Request) := (award r).bind fun
  | .ordinary s => some s
  | .agreed _ _ => none

def burden (r : Request) (p : Person) :=
  (cash r).bind fun s =>
    if p=r.payer then some s.ownPart else if p∈s.people then some s.each else none

def claim (r : Request) (p : Person) :=
  (cash r).bind fun s => if p∈s.people then some s.each else none

def Ordinary (r : Request) := SolePayer r ∧ Separate r

theorem ordinary_iff (r s) :
    cash r=some s ↔ Ordinary r ∧ s=shares r := by
  have e : cash r=some s ↔ award r=some (.ordinary s) := by
    cases h : award r with
    | none => simp [cash,h]
    | some u => cases u <;> simp [cash,h]
  rw [e,award_iff]
  constructor
  · rintro ⟨g,h,k⟩
    exact ⟨⟨⟨g.paid,g.money,g.cost,g.full,g.ordered,g.first,h⟩,g.separate⟩,k⟩
  rintro ⟨⟨g,a⟩,k⟩
  exact ⟨⟨g.payment,g.kind,g.cost,g.full,g.ordered,g.earlier,a⟩,g.terms,k⟩

theorem burden_iff (r p q) :
    burden r p=some q ↔ Ordinary r ∧ p∈names r ∧
      q.total=(duty r).face ∧ q.count=(names r).length := by
  cases q
  by_cases h : p=r.payer
  · subst p
    simp only [burden,Option.bind_eq_some,ordinary_iff]
    constructor
    · rintro ⟨_,⟨o,rfl⟩,e⟩
      simp [shares,Expense.unit] at e
      exact ⟨o,(Portions.joint o.1).2.1,e.1.symm,e.2.symm⟩
    rintro ⟨o,_,t,n⟩
    exact ⟨_,⟨o,rfl⟩,by simp [shares,Expense.unit,←t,←n]⟩
  simp [burden,Option.bind_eq_some,ordinary_iff,shares,h,Expense.othersDue,
    ite_some_none_eq_some,Expense.unit,List.mem_filter,and_assoc]
  intros; exact and_congr eq_comm eq_comm

theorem claim_iff (r p q) :
    claim r p=some q ↔ Ordinary r ∧ p∈names r ∧ p≠r.payer ∧
      q.total=(duty r).face ∧ q.count=(names r).length := by
  cases q
  simp [claim,Option.bind_eq_some,ordinary_iff,shares,Expense.othersDue,
    ite_some_none_eq_some,Expense.unit,List.mem_filter,and_assoc]
  intros; exact and_congr eq_comm eq_comm

theorem integer_iff (r p n) :
    (claim r p).bind Ratio.integer=some n ↔ Ordinary r ∧ p∈names r ∧ p≠r.payer ∧
      n*(names r).length=(duty r).face := by
  simp only [Option.bind_eq_some,claim_iff,Plural.integer_iff]
  constructor
  · rintro ⟨q,⟨g,m,k,t,c⟩,_,e⟩
    exact ⟨g,m,k,by rw [←c,←t,e]⟩
  rintro ⟨g,m,k,e⟩
  exact ⟨unit r,⟨g,m,k,rfl,rfl⟩,Nat.zero_lt_succ _,e⟩

theorem number {r} (g : Ordinary r) :
    Many.Distinct (othersDue r) ∧ (othersDue r).length+1=(names r).length := by
  have a := Portions.joint g.1
  have f : Frame (duty r) := ((JointDuty.determined_iff ..).mp a.1).1
  refine ⟨distinctFilter f.1 _,?_⟩
  suffices ∀ xs : List Person, Many.Distinct xs →
      (xs.filter (fun p => p != r.payer)).length + (if r.payer∈xs then 1 else 0)=xs.length from
    by simpa [Expense.othersDue,a.2.1] using this (names r) f.1
  intro xs h
  induction h with
  | nil => simp
  | @cons i xs fresh _ ih =>
    by_cases k : r.payer=i
    · subst i
      simp [fresh,List.filter] at *
      omega
    simp [List.filter,k,(bne_iff_ne ..).mpr (Ne.symm k)] at *
    omega



theorem conserved {r s} (h : cash r=some s) :
    Many.Distinct s.people ∧ s.people.length+1=(names r).length ∧
    0<s.each.count ∧ s.ownPart=s.each ∧ s.each.count=s.together.count ∧
    s.together.total=s.each.total*s.people.length ∧
    s.ownPart.total+s.together.total=(duty r).face*s.each.count ∧
    (∀ p,burden r p=some s.each ↔ p∈names r) ∧
    (∀ p,claim r p=some s.each ↔ p∈names r ∧ p≠r.payer) ∧ claim r r.payer=none := by
  obtain ⟨g,rfl⟩ := (ordinary_iff ..).mp h
  obtain ⟨d,n⟩ := number g
  refine ⟨d,n,Nat.zero_lt_succ _,rfl,rfl,rfl,?_,?_,?_,?_⟩
  · change (duty r).face + (duty r).face*(othersDue r).length=(duty r).face*(names r).length
    rw [←n,Nat.mul_succ,Nat.add_comm]
  · intro p
    rw [burden_iff]
    exact ⟨fun b => b.2.1,fun i => ⟨g,i,rfl,rfl⟩⟩
  · intro p
    rw [claim_iff]
    exact ⟨fun b => ⟨b.2.1,b.2.2.1⟩,fun i => ⟨g,i.1,i.2,rfl,rfl⟩⟩
  · simp [claim,h,shares,Expense.othersDue,List.mem_filter]

theorem externally {r u} (h : award r=some u) :
    run r=some ⟨filled r,some u⟩ ∧ size r≤sent r ∧ (∃ z,World r.x z) ∧
    ∀ d k,about r.x.c d k=true → Schedule.balance r.x d k=some 0 := by
  have a := (payment_iff r).mpr ((award_iff ..).mp h).1.paid
  have b : settle r (filled r)=some u := by simpa [award,run,a] using h
  exact ⟨by simp [run,a,b],(conservation_iff a).2.1,
    present _ ((ledger_iff ..).mp a).1.valid,(discharged_iff a).mp rfl⟩

theorem preserve (r : Request) (p : Person) (g : Separate r) :
    claim r p=Portions.initial r p := by
  by_cases k : SolePayer r
  · have a := (ordinary_iff r (shares r)).mpr ⟨⟨k,g⟩,rfl⟩
    simp [claim,a,shares,Portions.initial,(confirmed_iff ..).mpr k]
  have b : cash r=none := by
    cases h : cash r with
    | none => rfl
    | some s => exact (k ((ordinary_iff ..).mp h).1.1).elim
  simp [claim,b,Portions.initial,confirmed_iff,k]

theorem oldJoint (r : Request) (g : Separate r) (j : toAll r.x.c=true) (p d z) :
    claim r p=Expense.initial r p ∧
      (award r=some (.agreed d z) ↔ Expense.special r d=some z) := by
  have a : Grounds r ↔ Expense.Known r := by
    constructor
    · intro w
      have b := w.paid.resolve_right (fun t => Bool.noConfusion (t.distinctRights.symm.trans j))
      exact ⟨b,w.money,w.cost,w.full,w.ordered,w.first⟩
    rintro ⟨b,m,c,f,o,i⟩
    exact ⟨.inl b,m,c,f,o,i,g⟩
  rw [preserve _ _ g,Portions.initial,old_iff _ j,award_iff,a,Expense.agreed]
  exact ⟨rfl,Iff.rfl⟩

theorem covers {r} (a : Expense.Paid r ∨ AllPaid r) (d k)
    (m : about r.x.c d k=true) :
    ∃ n,ticks r.x.c d k=some n ∧ watch r.x d k (own r)=some n := by
  rcases a with h|h
  · exact ⟨_,(allOrEach _ _ _ _ h.1 h.2.1 m).mpr rfl,(Expense.everyone r h _ _ m).2⟩
  exact ⟨_,(everyPair h _ _ m).1,(everyPair h _ _ m).2.2.1⟩

theorem twoPayers {i j : Person} (ne : i ≠ j) (v n ws) :
    Portion.amount (Portion.payer i) v n ws + Portion.amount (Portion.payer j) v n ws ≤ n := by
  induction ws generalizing n with
  | nil => simp [Portion.amount]
  | cons w ws ih =>
    have t := ih (n-Portion.units v w)
    simp only [Portion.amount,Portion.payer,beq_iff_eq] at t ⊢
    by_cases a : w.what.giver=i
    · have b : w.what.giver≠j := a.symm ▸ ne
      simp only [a,if_true,ne,if_false] at *
      omega
    rw [if_neg a]
    split <;> omega



theorem uniquePayer {r t u v} (a : award r=some u) (b : award t=some v)
    (same : t.x=r.x) : r.payer=t.payer := by
  have h := ((award_iff ..).mp a).1.paid
  have g := ((award_iff ..).mp b).1.paid
  have s := ((ledger_iff ..).mp ((payment_iff ..).mpr h)).1
  obtain ⟨z,w⟩ := present _ s.valid
  apply Classical.byContradiction
  intro ne
  have zero (k) (m : k∈rights r) : Portions.due r k=0 := by
    have y : k∈holders r := by
      unfold rights at m
      split at m
      · simp at m; exact m.symm ▸ s.holder
      exact m
    have d : about r.x.c r.payer k=true := (endpoints ..).mpr ⟨s.payer,y⟩
    obtain ⟨n,e,c⟩ := covers h _ _ d
    obtain ⟨j,f,l⟩ := covers g r.payer k (by rw [same];exact d)
    rw [same] at f l
    obtain rfl := Option.some.inj (f.symm.trans e)
    obtain ⟨i,q,_,p⟩ := (Schedule.contribution ..).mp c
    obtain ⟨j',q',_,p'⟩ := (Schedule.contribution ..).mp l
    obtain rfl := Option.some.inj (q.symm.trans e)
    obtain rfl := Option.some.inj (q'.symm.trans e)
    have le := twoPayers ne (picked z.chosen) j' (entries r.x r.payer k)
    unfold own at p p'
    rw [p z w,p' z w] at le
    rw [Option.some.inj ((s.amounts _ m).symm.trans e)]
    omega
  have total := (zeroSum ..).mpr zero
  rw [s.total] at total
  have frame : Frame (duty r) := ((JointDuty.determined_iff ..).mp s.solidary).1
  exact Nat.ne_of_gt (Nat.mul_pos frame.2.2.2 s.valid.2.1) total

theorem byAnyHolder (r : Request) (j : Person) (m : j∈holders r)
    (a : Expense.Paid r ∨ AllPaid r) :
    Expense.Paid {r with holder:=j} ∨ AllPaid {r with holder:=j} := by
  rcases a with h|h
  · exact .inl (Expense.byEither _ _ h m)
  exact .inr ⟨h.solidarity,h.distinctRights,h.payer,m,h.every,h.amount⟩

theorem readdress {r u} (a : award r=some u) (j) (m : j∈holders r) :
    award {r with holder:=j}=some u := by
  obtain ⟨g,k⟩ := (award_iff ..).mp a
  exact (award_iff ..).mpr ⟨⟨byAnyHolder _ _ m g.paid,g.money,g.cost,g.full,
    g.ordered,g.first,g.separate⟩,by cases u <;> exact k⟩




structure Performance (r : Request) : Prop where
  solidary : fromAll r.x.c=true
  payer : r.payer∈names r
  holder : r.holder∈holders r
  valid : Valid r.x
  paid : ∀ k∈holders r,∃ q n,Right r.x.c r.payer k q ∧ n*q.count=q.total*r.x.c.scale ∧
    ∀ z,World r.x z → left r.x r.payer k n z=0 ∧
      credited r.x r.payer k (fun w => !(own r w)) n z=0

theorem performance_iff (r) : ledger r=some (filled r) ↔ Performance r := by
  constructor
  · intro h
    have s := ((ledger_iff ..).mp h).1
    refine ⟨s.solidary,s.payer,s.holder,s.valid,?_⟩
    intro k i
    obtain ⟨n,t,w⟩ := covers ((payment_iff ..).mp h) r.payer k ((endpoints ..).mpr ⟨s.payer,i⟩)
    obtain ⟨q,g,e⟩ := (measured ..).mp t
    refine ⟨_,_,g,e,?_⟩
    intro z a
    have b := (within _ _ _ _ _ _ w t).2 z a
    omega
  intro h
  have caps (k) (m : k∈holders r) : ∃ n,ticks r.x.c r.payer k=some n := by
    obtain ⟨q,n,g,e,_⟩ := h.paid k m
    exact ⟨_,(measured ..).mpr ⟨q,g,e⟩⟩
  have index (k) (m : k∈rights r) : k∈holders r := by
    unfold rights at m
    split at m
    · simp at m; exact m.symm ▸ h.holder
    exact m
  apply (filled_iff ..).mpr
  refine ⟨⟨h.solidary,h.payer,h.holder,?_,limits r h.solidary h.payer h.holder caps,h.valid⟩,?_⟩
  · intro k m
    obtain ⟨n,t⟩ := caps k (index k m)
    simp [Portions.due,t]
  intro k m
  obtain ⟨q,n,g,e,b⟩ := h.paid k (index k m)
  refine ⟨n,(measured ..).mpr ⟨_,g,e⟩,h.valid,?_⟩
  intro z w
  have t : credited r.x r.payer k (own r) n z +
      credited r.x r.payer k (fun u => !(own r u)) n z + left r.x r.payer k n z=n :=
    conservation ..
  simp only [(b z w).1,(b z w).2,Nat.add_zero] at t
  exact t

structure Facts (r : Request) : Prop where
  performance : Performance r
  currency : ∃ k,(duty r).object=.money k
  cost : r.expense=.yes
  full : r.full=.yes
  ordered : Trace.Admissible r.internal
  separate : Separate r
  initial : ∀ e∈r.internal,insideTransfer (duty r) r.x.asOf e=false
  ordinary : ∀ d,¬ Expense.Applies r d

theorem facts_iff (r) : Ordinary r ↔ Facts r := by
  constructor
  · rintro ⟨g,b⟩
    exact ⟨(performance_iff ..).mp ((payment_iff ..).mpr g.payment),
      g.kind,g.cost,g.full,g.ordered,b,g.earlier,g.terms⟩
  intro h
  exact ⟨⟨(payment_iff ..).mp ((performance_iff ..).mpr h.performance),h.currency,
    h.cost,h.full,h.ordered,h.initial,h.ordinary⟩,h.separate⟩



theorem recourse_iff (r p q) :
    (run r=some ⟨⟨sent r,(duty r).face*r.x.c.scale,0,0⟩,some (.ordinary (shares r))⟩ ∧
      burden r r.payer=some q ∧ claim r p=some q) ↔
    Facts r ∧ p∈names r ∧ p≠r.payer ∧ q.total=(duty r).face ∧ q.count=(names r).length := by
  rw [←facts_iff,claim_iff,burden_iff]
  refine ⟨fun h => h.2.2,?_⟩
  intro h
  have g := h.1
  have b : award r=some (.ordinary (shares r)) :=
    (award_iff ..).mpr ⟨⟨g.1.payment,g.1.kind,g.1.cost,g.1.full,g.1.ordered,
      g.1.earlier,g.2⟩,g.1.terms,rfl⟩
  exact ⟨(externally b).1,⟨g,(Portions.joint g.1).2.1,h.2.2.2⟩,h⟩

end Dogma.Plural.Payout

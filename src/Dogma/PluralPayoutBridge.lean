import Dogma.PluralPayout



set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Dogma.Plural.Payout.Bridge
open Active External External.Schedule BurdenSeveral BurdenSeveral.Portions ShareBack
open External.Schedule.Expense (Request duty size names)

def row (w : Wire) : Passive.Step :=
  ⟨w.uid,w.deal,w.time,⟨w.what.forKey,
    .paid w.what.giver w.what.recipient w.what.object w.what.units⟩⟩

def entry (r : Request) : Fraction.Entry :=
  {origin r with steps:=(wires r.x).map row}

structure Common (r : Request) : Prop where
  scope : Scope r
  sole : (duty r).group.holders.others=[]
  scale : r.x.c.scale=1
  divisible : wholeThing (group r.x.c)=false
  initial : r.internal=[]

theorem soleHolder {r} (c : Common r) :
    holders r=[r.holder] ∧ toAll r.x.c=false ∧
    rights r=[r.holder] ∧ Portions.due r r.holder=(duty r).face := by
  have a : holders r=[r.holder] := by
    have i := c.scope.holder
    simp [holders,Parties.Side.ids,c.sole] at i ⊢
    exact i.symm
  have b : toAll r.x.c=false := by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,m,j,n,d⟩ := ((JointDuty.determined_iff ..).mp h).2.1
    change i∈holders r at m
    change j∈holders r at n
    simp [a] at m n
    exact d (m.trans n.symm)
  have g : rights r=[r.holder] := by simp [rights,a]
  exact ⟨a,b,g,by simpa [g,sumOf,Expense.size,c.scale] using c.scope.total⟩

theorem ordered (ws : List Wire) (h : Trace.Admissible ws) :
    Trace.Admissible (ws.map row) := by
  induction h with
  | nil => exact .nil
  | cons a es _ sep ih =>
    refine .cons _ _ ih ?_
    intro e m
    obtain ⟨w,i,rfl⟩ := List.mem_map.mp m
    exact sep w i

theorem atCut (r : Request) :
    Trace.snapshot (entry r).steps (duty r).deal r.x.asOf=(entry r).steps := by
  have all (ws : List Wire) (m : ∀ w∈ws,w∈wires r.x) :
      Trace.snapshot (ws.map row) (duty r).deal r.x.asOf=ws.map row := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      obtain ⟨_,d,t,_⟩ := (inFile ..).mp (m w (.head _))
      have e : ((row w).deal==(duty r).deal && (row w).time.through r.x.asOf)=true :=
        Bool.and_eq_true _ _ |>.mpr ⟨(beq_iff_eq ..).mpr d,t⟩
      unfold Trace.snapshot at *
      simp [List.filter,e,ih (fun u j => m u (.tail _ j))]
  exact all _ (fun _ m => m)

theorem posted {r} (s : Scope r) (w) (m : w∈wires r.x) :
    Passive.event (entry r).b (row w)=some (w.what.giver,w.what.units) ∧
    Contract.insideTransfer (duty r) r.x.asOf (row w)=false := by
  obtain ⟨p,k,⟨a,b,o,t⟩,_⟩ := s.valid.2.2.2.2.2.2 w m
  have same : (duty r).object=w.what.object := o.2.2.2.1
  have f : Frame (duty r) := ((JointDuty.determined_iff ..).mp s.solidary).1
  have d := (Plural.separate _ f _ _ ((endpoints ..).mpr ⟨p,k⟩)).2 .payers
  refine ⟨(Passive.event_iff ..).mpr ⟨a,b,p,⟨_,k,?_⟩,t⟩,?_⟩
  · change Passive.Act.paid _ _ _ _ = Passive.Act.paid _ _ (duty r).object _
    rw [same]
  simp [Contract.insideTransfer,row,d]

theorem sameRows {r} (c : Common r) :
    entries r.x r.payer r.holder=wires r.x := by
  have a (ws : List Wire) (m : ∀ w∈ws,w∈wires r.x) :
      ws.filter (External.pool r.x.c r.payer r.holder)=ws := by
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have k : w.what.recipient∈holders r := (c.scope.valid.2.2.2.2.2.2 w (m w (.head _))).2.1
      simp [(soleHolder c).1] at k
      have q : External.pool r.x.c r.payer r.holder w=true := by simp [External.pool,k,c.scope.solidary]
      simp [List.filter,q,ih (fun u j => m u (.tail _ j))]
  exact a _ fun _ m => m



theorem accumulate {r} (s : Scope r) (v : Portion.Pick) (ws : List Wire)
    (inBook : ∀ w∈ws,w∈wires r.x) (use : ∀ w∈ws,v w=true) (b : Passive.Book) :
    byPerson r.payer (Passive.process (entry r).b b (ws.map row)).credits =
      byPerson r.payer b.credits + Portion.amount (own r) v b.due ws := by
  induction ws generalizing b with
  | nil => simp [Passive.process,Portion.amount]
  | cons w ws ih =>
    rw [List.map_cons,Passive.process,ih (fun u m => inBook u (.tail _ m))
      (fun u m => use u (.tail _ m))]
    have a := (posted s w (inBook _ (.head _))).1
    simp only [Passive.applyOne,a,Passive.credit,byPerson,Portion.amount,Portion.units,
      use w (.head _),if_true,own,Portion.payer,beq_iff_eq,eq_comm (a:=r.payer)]
    omega

def book (r : Request) := Passive.process (entry r).b (Passive.start (entry r).b) (entry r).steps

theorem sameCredit {r} (c : Common r) (z) (m : World r.x z) :
    (snapshot r z).used=byPerson r.payer (book r).credits := by
  obtain ⟨_,_,g,_⟩ := m
  have e (w) (i : w∈wires r.x) : picked z.chosen w=true :=
    g w i true (by simp [dated,(soleHolder c).2.1])
  have eq := accumulate c.scope _ _ (fun _ h => h) e (Passive.start (entry r).b)
  rw [show book r=Passive.process (entry r).b (Passive.start (entry r).b)
    ((wires r.x).map row) from rfl,eq]
  simp [snapshot,(soleHolder c).2.2.1,sumOf,part,credited,sameRows c,
    (soleHolder c).2.2.2,Passive.start,byPerson]
  rfl

theorem full_iff {r} (c : Common r) :
    (Expense.Paid r ∨ AllPaid r) ↔ byPerson r.payer (book r).credits=(duty r).face := by
  rw [←payment_iff,ledger_iff,and_iff_right c.scope]
  have t : size r=(duty r).face := by simp [Expense.size,c.scale]
  constructor
  · intro h
    obtain ⟨z,w⟩ := present _ c.scope.valid
    rw [←sameCredit c z w,h z w]
    exact t
  intro h z w
  have b := counted c.scope z
  have e := (sameCredit c z w).trans (h.trans t.symm)
  have d : (snapshot r z).sent=sent r := rfl
  cases q : snapshot r z
  rw [q] at b e d
  simp only [filled,Ledger.mk.injEq] at *
  exact ⟨d,e,by omega,by omega⟩

theorem basis_iff {r} (c : Common r) :
    Fraction.Basis (entry r) ↔ (Expense.Paid r ∨ AllPaid r) ∧ r.expense=.yes := by
  have f := (JointDuty.determined_iff ..).mp c.scope.solidary
  have a : Passive.Ready (entry r).b := ⟨f.1,f.2.1,f.2.2,c.sole,c.divisible⟩
  have o : Trace.ordered (entry r).steps=true :=
    (Trace.ordered_iff ..).mpr (ordered _ c.scope.valid.2.2.2.2.2.1)
  have s : Trace.snapshot (entry r).steps (entry r).b.file.deal (entry r).t=(entry r).steps :=
    atCut r
  have i : (entry r).b.file.group.payers.member (entry r).payer=true :=
    (Parties.member_iff ..).mpr c.scope.payer
  have b := Passive.conserved (entry r).b (entry r).steps (Passive.start (entry r).b)
  have n : (book r).due+sum (book r).credits=(duty r).face :=
    b.2.1.trans (Nat.add_zero _)
  have w := ShareBack.portions r.payer (book r).credits
  rw [←Fraction.usable,full_iff c]
  simp only [Fraction.readyAt,s,ShareBack.single,o,(Passive.ready_iff ..).mpr a,i,
    Bool.and_eq_true,beq_iff_eq,true_and]
  change (((book r).due=0 ∧ byPerson r.payer (book r).credits=(duty r).face) ∧
    r.expense=.yes) ∧ _ ↔ _
  exact ⟨fun h => ⟨h.1.1.2,h.1.2⟩,fun h => ⟨⟨⟨by have := h.1; omega,h.1⟩,h.2⟩,rfl⟩⟩

theorem text_iff (r : Request) (d : Contract.Deed) :
    Expense.Applies r d ↔ Fraction.Cash.textInForce (entry r) r.signatures d=true ∨
      Fraction.Cash.clash (entry r) r.signatures d=true := by
  rw [←Expense.applicable,Fraction.Cash.forPayer,Fraction.Cash.inconsistent]
  simp only [Expense.active,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne]
  change _ ↔ (d.duty=duty r ∧ d.payer=r.payer ∧ d.startAt.through r.x.asOf=true ∧
    Contract.allParties d r.signatures=true) ∨
    (d.duty.key=(duty r).key ∧ d.duty.deal=(duty r).deal ∧ d.duty≠duty r ∧
    d.startAt.through r.x.asOf=true ∧ Contract.allParties d r.signatures=true)
  by_cases k : d.duty=duty r <;> simp [k,and_assoc,and_left_comm,and_comm]

theorem clear_iff (r) :
    Fraction.Cash.clear (entry r) r.signatures=true ↔ ∀ d,¬ Expense.Applies r d := by
  simp only [Fraction.Cash.arbitrary,text_iff,not_or,Bool.not_eq_true]

theorem unchanged (r : Request) :
    Fraction.Cash.forActual (entry r) r.signatures=entry r := by
  unfold Fraction.Cash.forActual
  split <;> rfl



theorem oldCash {r} (c : Common r) :
    cash r=Fraction.Cash.inspect (entry r) r.full r.signatures := by
  have all : ∀ e∈(entry r).steps, Contract.insideTransfer (duty r) r.x.asOf e=false := by
    intro e m
    obtain ⟨w,i,rfl⟩ := List.mem_map.mp m
    exact (posted c.scope w i).2
  have eq (s) : cash r=some s ↔ Fraction.Cash.inspect (entry r) r.full r.signatures=some s := by
    rw [ordinary_iff,Fraction.Cash.money,unchanged,basis_iff c,←Fraction.Cash.clear_iff,
      clear_iff]
    constructor
    · rintro ⟨⟨g,_⟩,h⟩
      exact ⟨⟨g.payment,g.cost⟩,g.kind,g.full,g.terms,all,h⟩
    rintro ⟨⟨p,e⟩,m,f,t,_,h⟩
    exact ⟨⟨⟨p,m,e,f,by rw [c.initial];exact .nil,by simp [c.initial],t⟩,
      by simp [Separate,c.initial]⟩,h⟩
  cases a : cash r with
  | some s => exact ((eq s).mp a).symm
  | none =>
    cases b : Fraction.Cash.inspect (entry r) r.full r.signatures with
    | none => rfl
    | some s => rw [(eq s).mpr b] at a; cases a

theorem oldTable {r s} (c : Common r) (h : cash r=some s) (xs) :
    Fraction.integerTable (entry r)=some (.costs xs) ↔
    ∃ n,s.each.integer=some n ∧ xs=others r.payer (equalTable (names r) n) := by
  obtain ⟨⟨g,_⟩,rfl⟩ := (ordinary_iff ..).mp h
  exact Fraction.old (entry r) ((basis_iff c).mpr ⟨g.payment,g.cost⟩) xs

end Dogma.Plural.Payout.Bridge

import Dogma.CreditPool
import Dogma.RankMovement



set_option autoImplicit false

namespace Dogma.Rank.Local

def compatible (c : Pact) : Bool :=
  Order.fixed [c.senior,c.junior] &&
  c.junior.debtor == c.senior.debtor && c.junior.creditor != c.senior.creditor &&
  c.junior.debtor != c.junior.creditor && c.senior.debtor != c.senior.creditor &&
  c.junior.conduct == .doAct && c.senior.conduct == .doAct &&
  c.juniorAssent && c.seniorAssent && c.terms.legal

def quoted (c : Pact) := compatible c && c.junior.object == c.senior.object

def BankPair (c : Pact) : Prop :=
  (c.junior.deal,c.junior.key) ≠ (c.senior.deal,c.senior.key) ∧
  c.junior.debtor = c.senior.debtor ∧ c.junior.creditor ≠ c.senior.creditor ∧
  c.junior.debtor ≠ c.junior.creditor ∧ c.senior.debtor ≠ c.senior.creditor ∧
  c.junior.conduct = .doAct ∧ c.senior.conduct = .doAct ∧
  c.juniorAssent = true ∧ c.seniorAssent = true ∧ c.terms.legal = true ∧
  c.junior.object = c.senior.object

theorem stable_iff (j s : Bond) :
    Order.Stable [s,j] ↔ (j.deal,j.key) ≠ (s.deal,s.key) := by
  simp [Order.Stable,ne_eq,Prod.mk.injEq]
  constructor
  · rintro (d|k) u v
    · exact d u.symm
    · exact k v.symm
  · intro h
    by_cases d : s.deal = j.deal
    · exact .inr (Ne.symm (h d.symm))
    · exact .inl d

theorem quoted_iff (c : Pact) : quoted c = true ↔ BankPair c := by
  simp [quoted,compatible,Order.stable_iff,stable_iff,BankPair,and_assoc]

theorem collision (c : Pact) (hd : c.junior.deal = c.senior.deal)
    (hk : c.junior.key = c.senior.key) : compatible c = false ∧ ¬ BankPair c := by
  have bad : Order.fixed [c.senior,c.junior] = false := by
    rw [← Bool.not_eq_true,Order.stable_iff,stable_iff]
    simp [hd,hk]
  simp [compatible,bad,BankPair,hd,hk]


theorem old_compatible (c : Pact) :
    Rank.compatible c = (compatible c && c.junior.key != c.senior.key) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Rank.compatible,compatible,Bool.and_eq_true,bne_iff_ne,
    Order.stable_iff,stable_iff,and_assoc]
  constructor
  · rintro ⟨d,k,j,s,u,a,b,r,t,l⟩
    exact ⟨fun e => u (congrArg Prod.snd e),d,k,j,s,a,b,r,t,l,u⟩
  · rintro ⟨_,d,k,j,s,a,b,r,t,l,u⟩
    exact ⟨d,k,j,s,u,a,b,r,t,l⟩

theorem old_pair (c : Pact) :
    Rank.BankPair c ↔ BankPair c ∧ c.junior.key ≠ c.senior.key := by
  rw [← Rank.quoted_iff,← quoted_iff]
  simp only [Rank.quoted,quoted,old_compatible,Bool.and_eq_true,bne_iff_ne]
  exact ⟨fun ⟨⟨p,k⟩,o⟩ => ⟨⟨p,o⟩,k⟩,fun ⟨⟨p,o⟩,k⟩ => ⟨⟨p,k⟩,o⟩⟩

def bound (c : Pact) (p : Person) := quoted c && side (parties c) p

theorem scope_iff (c : Pact) (p : Person) :
    bound c p = true ↔ BankPair c ∧ (p = c.junior.creditor ∨ p = c.senior.creditor ∨
    c.debtorAssent = true ∧ p = c.junior.debtor) := by
  rw [bound,Bool.and_eq_true,quoted_iff,side_iff]
  unfold parties
  split <;> simp_all

theorem debtor_iff (c : Pact) :
    bound c c.junior.debtor = true ↔ BankPair c ∧ c.debtorAssent = true := by
  rw [scope_iff]
  constructor
  · rintro ⟨p,h⟩
    have d := p.2.1
    have j := p.2.2.2.1
    have s := p.2.2.2.2.1
    rw [← d] at s
    exact ⟨p,((h.resolve_left j).resolve_left s).1⟩
  · exact fun ⟨p,h⟩ => ⟨p,.inr (.inr ⟨h,rfl⟩)⟩

theorem knowledge (c : Pact) (k : Bool) (p : Person) :
    bound {c with knows:=k} p = bound c p := rfl

def approve (c : Pact) (xs : Order.Acts) := quoted c && Order.both c xs (Order.version c)

def Signed (c : Pact) (xs : Order.Acts) :=
  BankPair c ∧ (c.senior.creditor,Order.version c) ∈ xs ∧
    (c.junior.creditor,Order.version c) ∈ xs

theorem approve_iff (c xs) : approve c xs = true ↔ Signed c xs := by
  simp [approve,Signed,quoted_iff,Order.both,Order.signed_iff]

theorem old_approve (c xs) :
    Order.approve c xs = (approve c xs && c.junior.key != c.senior.key) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Order.approve_iff,Bool.and_eq_true,approve_iff,Signed,old_pair,bne_iff_ne]
  exact ⟨fun ⟨⟨p,k⟩,q⟩ => ⟨⟨p,q⟩,k⟩,fun ⟨⟨p,q⟩,k⟩ => ⟨⟨p,k⟩,q⟩⟩

theorem agreed_iff (c : Pact) (ss : Order.Signatures) (h : BankPair c) :
    Order.agreed .alike c.junior.debtor [c.senior,c.junior] ss = true ↔
    (c.senior.creditor,[c.senior,c.junior]) ∈ ss ∧
    (c.junior.creditor,[c.senior,c.junior]) ∈ ss := by
  obtain ⟨u,d,k,j,s,_,_,_,_,_,o⟩ := h
  have fix := (stable_iff ..).mpr u
  rw [d] at j
  simp [Order.agreed_iff,Order.Collective,fix,d,k,Ne.symm k,Ne.symm j,Ne.symm s,o]

theorem complete_iff (c : Pact) (xs : Order.Acts) (h : BankPair c) :
    Order.complete c xs = true ↔ (c.senior.creditor,Order.line c) ∈ xs ∧
      (c.junior.creditor,Order.line c) ∈ xs := by
  have mark (p : Person) : (p,[c.senior,c.junior]) ∈
      ((xs.filter (fun y => y.2 == Order.line c)).map (fun y => (y.1,[c.senior,c.junior]))) ↔
      (p,Order.line c) ∈ xs := by
    simp only [List.mem_map,List.mem_filter,beq_iff_eq,Prod.mk.injEq,and_true]
    exact ⟨fun ⟨⟨a,b⟩,⟨m,e⟩,t⟩ => by dsimp at e t; subst a b; exact m,
      fun g => ⟨(p,Order.line c),⟨g,rfl⟩,rfl⟩⟩
  rw [Order.complete,agreed_iff _ _ h,mark,mark]

theorem pool_iff (c : Pact) (p : Order.Pool.Proposal) (ms : Order.Pool.Marks)
    (h : BankPair c) (d : p.debtor = c.junior.debtor)
    (rows : Order.Pool.claims p = [c.senior,c.junior]) :
    Order.Pool.accepted p ms = true ↔ Order.Pool.budget p = true ∧
    (c.senior.creditor,p) ∈ ms ∧ (c.junior.creditor,p) ∈ ms := by
  rw [Order.Pool.accepted,Bool.and_eq_true,d,rows,agreed_iff _ _ h]
  simp only [← rows,Order.Pool.trace]



theorem from_order (c : Pact) (ss : Order.Signatures) (h :
    Order.agreed .alike c.junior.debtor [c.senior,c.junior] ss = true) :
    BankPair c ↔ c.junior.conduct = .doAct ∧ c.senior.conduct = .doAct ∧
      c.juniorAssent = true ∧ c.seniorAssent = true ∧ c.terms.legal = true := by
  obtain ⟨keys,two,all⟩ := (Order.agreed_iff ..).mp h
  have j : c.junior ∈ [c.senior,c.junior] := by simp
  have s : c.senior ∈ [c.senior,c.junior] := by simp
  have d := (all _ s).1
  have x := (all _ j).2.1
  have y := (all _ s).2.1
  have o := ((all _ j).2.2.2.resolve_left (by decide)) _ s
  have k : c.junior.creditor ≠ c.senior.creditor := by
    intro same
    simp [same] at two
  have u := (stable_iff ..).mp keys
  simp [BankPair,u,d,k,Ne.symm x,Ne.symm y,o]

theorem approve_from_line (c xs) (q : Order.complete c xs = true) :
    approve c xs = true ↔ c.junior.conduct = .doAct ∧ c.senior.conduct = .doAct ∧
      c.juniorAssent = true ∧ c.seniorAssent = true ∧ c.terms.legal = true ∧
      (c.senior.creditor,Order.version c) ∈ xs ∧ (c.junior.creditor,Order.version c) ∈ xs := by
  unfold Order.complete at q
  simp only [approve_iff,Signed,from_order c _ q,and_assoc]

theorem approve_from_pool (c : Pact) (p : Order.Pool.Proposal) (ms : Order.Pool.Marks)
    (xs : Order.Acts) (planOK : Order.Pool.accepted p ms = true)
    (d : p.debtor = c.junior.debtor) (rows : Order.Pool.claims p = [c.senior,c.junior]) :
    approve c xs = true ↔ c.juniorAssent = true ∧ c.seniorAssent = true ∧
      c.terms.legal = true ∧ (c.senior.creditor,Order.version c) ∈ xs ∧
      (c.junior.creditor,Order.version c) ∈ xs := by
  have order := (Bool.and_eq_true ..).mp planOK |>.2
  have terms := ((Order.Pool.consent ..).mp planOK).2.1
  rw [d,rows] at order
  rw [rows] at terms
  have j := (terms c.junior (by simp)).1
  have s := (terms c.senior (by simp)).1
  simp [approve_iff,Signed,from_order c _ order,j,s,and_assoc]

theorem same_text (c z : Pact) (h : approve c (Order.marks z (Order.version z)) = true) :
    c.serial = z.serial ∧ c.senior = z.senior ∧ c.junior = z.junior ∧ c.terms = z.terms := by
  have m := ((approve_iff ..).mp h).2.1
  simp [Order.marks,Order.version] at m
  rcases m with ⟨_,e⟩|⟨_,e⟩ <;> exact e


def forbidden (c : Pact) (a : Pursuit) :=
  bound c a.initiator && a.initiator == c.junior.creditor &&
  a.requestedFrom == c.junior.debtor && a.underKey == c.junior.key &&
  decide (0 < c.junior.units ∧ 0 < c.senior.units ∧
    0 < c.terms.owed (min c.junior.units a.keep))

def request (c : Pact) (a : Item Pursuit) := a.deal == c.junior.deal && forbidden c a.what

theorem action_iff (c : Pact) (a : Pursuit) :
    forbidden c a = true ↔ BankPair c ∧ a.initiator = c.junior.creditor ∧
    a.requestedFrom = c.junior.debtor ∧ a.underKey = c.junior.key ∧
    0 < c.junior.units ∧ 0 < c.senior.units ∧ 0 < c.terms.owed (min c.junior.units a.keep) := by
  simp only [forbidden,Bool.and_eq_true,scope_iff,beq_iff_eq,decide_eq_true_eq,and_assoc]
  exact ⟨fun ⟨p,_,k⟩ => ⟨p,k⟩,fun ⟨p,k,a⟩ => ⟨p,.inl k,k,a⟩⟩

theorem request_iff (c : Pact) (a : Item Pursuit) :
    request c a = true ↔ a.deal = c.junior.deal ∧ BankPair c ∧
    a.what.initiator = c.junior.creditor ∧ a.what.requestedFrom = c.junior.debtor ∧
    a.what.underKey = c.junior.key ∧ 0 < c.junior.units ∧ 0 < c.senior.units ∧
    0 < c.terms.owed (min c.junior.units a.what.keep) := by
  rw [request,Bool.and_eq_true,beq_iff_eq,action_iff]



def proceedings (c : Pact) (x : Item Delivery) :=
  quoted c && !c.debtorAssent && c.junior.direct x && decide (x.what.units ≤ c.junior.units)

def Cause (c : Pact) (x : Item Delivery) :=
  BankPair c ∧ c.debtorAssent = false ∧ Qualifies c.junior x ∧ x.what.units ≤ c.junior.units

theorem cause_iff (c x) : proceedings c x = true ↔ Cause c x := by
  simp [proceedings,Cause,quoted_iff,direct_iff,and_assoc]

def transferRequired (c : Pact) (x : Item Delivery) :=
  proceedings c x && decide (0 < c.senior.units ∧ 0 < (duty c x).units)

theorem required_iff (c x) : transferRequired c x = true ↔
    Cause c x ∧ 0 < c.senior.units ∧ 0 < c.terms.owed x.what.units := by
  simp [transferRequired,cause_iff,duty]

def distribute (c : Pact) (x : Item Delivery) (ys : List (Item Delivery)) (t : Moment) :=
  if proceedings c x && Trace.ordered (x::ys) && x.time.through t then
    reconcile c.junior.units c.senior.units x.what.units (duty c x).units
      (volume (duty c x) t ys)
  else none

def Law (c : Pact) (x : Item Delivery) (ys : List (Item Delivery)) (t : Moment) (s : State) :=
  Cause c x ∧ Trace.Admissible (x::ys) ∧ x.time.through t = true ∧
  ∃ n, Received (duty c x) t ys n ∧
    Balanced c.junior.units c.senior.units x.what.units (c.terms.owed x.what.units) n s

theorem guarded {α : Type} (p : Bool) (m : Option α) (x : α) :
    (if p then m else none) = some x ↔ p = true ∧ m = some x := by
  cases p <;> simp

theorem distribute_iff (c x ys t s) : distribute c x ys t = some s ↔ Law c x ys t s := by
  simp only [distribute,Law,← received_iff,exists_eq_left',guarded,
    Bool.and_eq_true,cause_iff,Trace.ordered_iff,allocation_iff,and_assoc,duty]

def jointly (c : Pact) (x : Item Delivery) (ys : List (Item Delivery)) (t : Moment) :=
  (distribute c x ys t).bind fun s => (completion s).map fun n => (s,n)

theorem jointly_iff (c x ys t s n) : jointly c x ys t = some (s,n) ↔
    Law c x ys t s ∧ c.terms.owed x.what.units + n = c.senior.units := by
  have link (h : Law c x ys t s) :
      s.toForward + n = s.seniorOpen ↔ c.terms.owed x.what.units + n = c.senior.units := by
    obtain ⟨_,_,_,_,_,k⟩ := h
    unfold Balanced at k
    omega
  constructor
  · intro h
    obtain ⟨b,h,m⟩ := Option.bind_eq_some.mp h
    obtain ⟨r,u,e⟩ := Option.map_eq_some'.mp m
    cases e
    have law := (distribute_iff ..).mp h
    exact ⟨law,(link law).mp ((completion_iff ..).mp u)⟩
  · rintro ⟨h,k⟩
    simp [jointly,(distribute_iff ..).mpr h,(completion_iff ..).mpr ((link h).mpr k)]

theorem title (c x ys t s) (h : distribute c x ys t = some s) :
    (resulting c s).deal = c.senior.deal ∧ (resulting c s).key = c.senior.key ∧
    (resulting c s).debtor = c.junior.debtor ∧ (resulting c s).creditor = c.junior.creditor ∧
    (resulting c s).units = volume (duty c x) t ys ∧
    s.juniorOpen + s.seniorOpen + s.titleMoved + x.what.units = c.junior.units + c.senior.units := by
  obtain ⟨⟨p,_⟩,_,_,m,f,k⟩ := (distribute_iff ..).mp h
  exact ⟨rfl,rfl,p.2.1.symm,rfl,k.2.2.2.2.trans ((received_iff ..).mpr f).symm,
    (conserved ((allocation_iff ..).mpr k)).1⟩

def assess (c : Pact) (due : Moment) (rules : List Standard.Rule)
    (v : Standard.Reading) (e : Quality.Event) (ys : List (Item Delivery)) (t : Moment) :=
  (Quality.inspect v ⟨c.junior,due,rules⟩ e,
    if e.received then distribute c e.act ys t else none)

theorem assess_iff (c due rules v e ys t s) :
    (assess c due rules v e ys t).2 = some s ↔ e.received = true ∧ Law c e.act ys t s := by
  simp only [assess,guarded,distribute_iff]

theorem coherent (c due rules v e ys t s) :
    (assess c due rules v e ys t).1.finished = true ∧
    (assess c due rules v e ys t).2 = some s ↔
    Quality.Exact v ⟨c.junior,due,rules⟩ e ∧ e.received = true ∧ Law c e.act ys t s := by
  rw [assess_iff]
  simp [assess,Quality.complete_iff,and_assoc]


def stage (c : Pact) (floor : Nat) (prior : List (Item Delivery)) (e : Quality.Event)
    (later : List (Item Delivery)) :=
  quoted c && c.terms == Split.priority floor && decide (0 < floor ∧ floor ≤ c.senior.units) &&
    Trace.ordered (prior ++ e.act::later) && volume c.junior e.act.time prior == 0

def obeys (c : Pact) (floor : Nat) (due : Moment) (rules : List Standard.Rule)
    (v : Standard.Reading) (prior : List (Item Delivery)) (e : Quality.Event)
    (later : List (Item Delivery)) : Option Bool :=
  if stage c floor prior e later then
    some ((Quality.inspect v ⟨c.junior,due,rules⟩ e).finished &&
      (!bound c c.junior.debtor || decide (floor ≤ volume c.senior e.act.time prior)))
  else none

theorem stage_iff (c floor prior e later) : stage c floor prior e later = true ↔
    BankPair c ∧ c.terms = .priority floor ∧ 0 < floor ∧ floor ≤ c.senior.units ∧
    Trace.Admissible (prior ++ e.act::later) ∧ Received c.junior e.act.time prior 0 := by
  simp [stage,quoted_iff,Trace.ordered_iff,received_iff,and_assoc]

theorem obeys_iff (c floor due rules v prior e later flag) :
    obeys c floor due rules v prior e later = some flag ↔
    stage c floor prior e later = true ∧
    (flag = true ↔ Quality.Exact v ⟨c.junior,due,rules⟩ e ∧ e.received = true ∧
      (c.debtorAssent = true → ∃ n, Received c.senior e.act.time prior n ∧ floor ≤ n)) := by
  rw [obeys,guarded,Option.some.injEq]
  apply and_congr_right
  intro k
  have p := ((stage_iff ..).mp k).1
  rw [eq_comm, Bool.eq_iff_iff]
  cases a : c.debtorAssent <;>
    simp [Quality.complete_iff,← received_iff,← Bool.not_eq_true,debtor_iff,p,and_assoc,a]

theorem noReallocation (c : Pact) (h : c.debtorAssent = true) (x ys t) :
    distribute c x ys t = none := by simp [distribute,proceedings,h]

section Previous
variable {c : Pact}

theorem compatible_eq (h : c.junior.key ≠ c.senior.key) :
    compatible c = Rank.compatible c := by
  rw [old_compatible]
  simp [h]

theorem pair_iff (h : c.junior.key ≠ c.senior.key) :
    BankPair c ↔ Rank.BankPair c := by
  simp [old_pair,h]

theorem quoted_eq (h : c.junior.key ≠ c.senior.key) :
    quoted c = Rank.quoted c := by
  rw [quoted,compatible_eq h]; rfl

theorem bound_eq (h : c.junior.key ≠ c.senior.key) (p) :
    bound c p = Rank.bound c p := by
  rw [bound,quoted_eq h]; rfl

theorem approve_eq (h : c.junior.key ≠ c.senior.key) (xs) :
    approve c xs = Order.approve c xs := by
  rw [old_approve]
  simp [h]

theorem forbidden_eq (h : c.junior.key ≠ c.senior.key) (a) :
    forbidden c a = Rank.forbidden c a := by
  rw [forbidden,bound_eq h]; rfl

theorem proceedings_eq (h : c.junior.key ≠ c.senior.key) (x) :
    proceedings c x = Rank.proceedings c x := by
  rw [proceedings,quoted_eq h]; rfl

theorem required_eq (h : c.junior.key ≠ c.senior.key) (x) :
    transferRequired c x = Rank.transferRequired c x := by
  rw [transferRequired,proceedings_eq h]; rfl

theorem distribute_eq (h : c.junior.key ≠ c.senior.key) (x ys t) :
    distribute c x ys t = Rank.distribute c x ys t := by
  rw [distribute,proceedings_eq h]; rfl

theorem jointly_eq (h : c.junior.key ≠ c.senior.key) (x ys t) :
    jointly c x ys t = Rank.jointly c x ys t := by
  rw [jointly,distribute_eq h]; rfl

theorem assess_eq (h : c.junior.key ≠ c.senior.key) (due rules v e ys t) :
    assess c due rules v e ys t = Proper.assess c due rules v e ys t := by
  rw [assess,distribute_eq h]; rfl

theorem stage_eq (h : c.junior.key ≠ c.senior.key) (floor prior e later) :
    stage c floor prior e later = Proper.stage c floor prior e later := by
  rw [stage,quoted_eq h]; rfl

theorem obeys_eq (h : c.junior.key ≠ c.senior.key) (floor due rules v prior e later) :
    obeys c floor due rules v prior e later = Proper.obeys c floor due rules v prior e later := by
  rw [obeys,stage_eq h,bound_eq h]; rfl

end Previous
end Dogma.Rank.Local

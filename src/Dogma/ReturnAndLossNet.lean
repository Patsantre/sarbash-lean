import Dogma.ReturnAndLossAudit




set_option autoImplicit false
namespace Dogma.Cession.Exchange.ReturnAndLoss
open Bank Bank.Receipts

inductive Head where | price | interest | furtherLoss
  deriving DecidableEq, Repr

structure Authority where
  move : Move
  ground : Key
  transfer : Item Delivery
  known : Moment
  evidence : Evidence
  deriving DecidableEq, Repr

structure Routing where
  back : Key
  fee : Key
  extra : Key
  third : Option Authority
  deriving DecidableEq, Repr

def key (p : Routing) : Head → Key
  | .price => p.back
  | .interest => p.fee
  | .furtherLoss => p.extra

def face (a : Basis) : Head → Nat
  | .price => a.refund
  | .interest => a.finance
  | .furtherLoss => a.other

def obligationFor (i : Inventory) (p : Routing) (a : Basis) (l : Head) : Bond :=
  ⟨key p l,i.b.x.contract,i.b.x.m.id,.derived i.b.x.m.id,i.b.x.m.old,i.b.x.m.next,
   .doAct,.money i.currency,face a l⟩



def incoming (i : Inventory) (e : Item Delivery) :=
  e.deal == i.b.x.contract && e.what.recipient == i.b.x.m.next &&
  e.what.object == .money i.currency && e.time.through i.b.t && decide (0 < e.what.units)

def Inflow (i : Inventory) (e : Item Delivery) :=
  e.deal = i.b.x.contract ∧ e.what.recipient = i.b.x.m.next ∧
  e.what.object = .money i.currency ∧ e.time.through i.b.t = true ∧ 0 < e.what.units

theorem incoming_iff (i e) : incoming i e = true ↔ Inflow i e := by
  simp [incoming,Inflow,and_assoc]

def assigned (p : Routing) (e : Item Delivery) :=
  e.what.forKey == p.back || e.what.forKey == p.fee || e.what.forKey == p.extra

def authority (i : Inventory) (p : Routing) (useThird : Bool) :=
  match p.third with
  | none => !useThird
  | some z =>
    z.move == i.b.x.m && z.ground == i.b.u.ground &&
    decide (z.transfer ∈ i.b.s.entries) && incoming i z.transfer && assigned p z.transfer &&
    z.transfer.what.giver != i.b.x.m.old && z.transfer.what.giver != i.b.x.m.next &&
    z.transfer.time.through z.known && z.known.through i.b.seen && z.evidence.allows useThird

def AuthorityFits (i : Inventory) (p : Routing) (useThird : Bool) : Prop :=
  match p.third with
  | none => useThird = false
  | some z =>
    z.move = i.b.x.m ∧ z.ground = i.b.u.ground ∧
    z.transfer ∈ i.b.s.entries ∧ Inflow i z.transfer ∧
    (z.transfer.what.forKey = p.back ∨ z.transfer.what.forKey = p.fee ∨
      z.transfer.what.forKey = p.extra) ∧
    z.transfer.what.giver ≠ i.b.x.m.old ∧ z.transfer.what.giver ≠ i.b.x.m.next ∧
    z.transfer.time.through z.known = true ∧ z.known.through i.b.seen = true ∧
    useThird ∈ z.evidence.options

theorem authority_iff (i p u) : authority i p u = true ↔ AuthorityFits i p u := by
  cases eq : p.third <;>
    simp [authority,AuthorityFits,eq,incoming_iff,assigned,Evidence.option_iff,and_assoc,or_assoc]



def later (i : Inventory) (p : Routing) (e : Item Delivery) :=
  !(incoming i e && assigned p e) ||
  (i.b.x.m.date.earlier e.time &&
    (e.what.forKey != p.back || i.b.ps.all fun x => x.time.earlier e.time) &&
    (e.what.forKey != p.fee || (receipts i.b i.f).all fun x => x.time.earlier e.time) &&
    (e.what.forKey != p.extra || (serviceRows i).all fun x => x.time.earlier e.time))

def Later (i : Inventory) (p : Routing) (e : Item Delivery) :=
  Inflow i e → (e.what.forKey = p.back ∨ e.what.forKey = p.fee ∨ e.what.forKey = p.extra) →
  i.b.x.m.date.earlier e.time = true ∧
  (e.what.forKey = p.back → ∀ x ∈ i.b.ps, x.time.earlier e.time = true) ∧
  (e.what.forKey = p.fee → ∀ x ∈ receipts i.b i.f, x.time.earlier e.time = true) ∧
  (e.what.forKey = p.extra → ∀ x ∈ serviceRows i, x.time.earlier e.time = true)

theorem later_iff (i p e) : later i p e = true ↔ Later i p e := by
  have imp (b c : Bool) : (!b || c) = true ↔ (b = true → c = true) := by
    cases b <;> simp
  have neq (a b : Key) (c : Bool) : (a != b || c) = true ↔ (a = b → c = true) := by
    by_cases h : a = b <;> simp [h]
  rw [later,imp]
  simp only [Later,assigned,Bool.and_eq_true,Bool.or_eq_true,neq,incoming_iff,
    List.all_eq_true,beq_iff_eq,or_assoc,and_assoc,and_imp]

def distinctKeys (i : Inventory) (p : Routing) :=
  p.back != p.fee && p.back != p.extra && p.fee != p.extra &&
  p.back != i.b.x.priceKey && p.fee != i.b.x.priceKey && p.extra != i.b.x.priceKey

def Separated (i : Inventory) (p : Routing) :=
  p.back ≠ p.fee ∧ p.back ≠ p.extra ∧ p.fee ≠ p.extra ∧
  p.back ≠ i.b.x.priceKey ∧ p.fee ≠ i.b.x.priceKey ∧ p.extra ≠ i.b.x.priceKey

def checkRoute (i : Inventory) (p : Routing) (u : Bool) :=
  distinctKeys i p && authority i p u && i.b.s.entries.all (later i p)

def Route (i : Inventory) (p : Routing) (u : Bool) :=
  Separated i p ∧ AuthorityFits i p u ∧ ∀ e ∈ i.b.s.entries, Later i p e

theorem route_iff (i p u) : checkRoute i p u = true ↔ Route i p u := by
  simp [checkRoute,Route,distinctKeys,Separated,authority_iff,List.all_eq_true,later_iff,and_assoc]



def covers (p : Routing) (u : Bool) (e : Item Delivery) :=
  u && p.third.any (fun z => z.transfer == e)

def mark (i : Inventory) (p : Routing) (u : Bool) (e : Item Delivery) :=
  {e with what := {e.what with giver := if covers p u e then i.b.x.m.old else e.what.giver}}

def journal (i : Inventory) (p : Routing) (u : Bool) := i.b.s.entries.map (mark i p u)

theorem direct_journal (i p) : journal i p false = i.b.s.entries := by
  unfold journal
  generalize i.b.s.entries = es
  induction es with
  | nil => rfl
  | cons e es ih => exact congrArg (List.cons e) ih

def Applies (i : Inventory) (p : Routing) (u : Bool) (l : Head) (e : Item Delivery) :=
  Inflow i e ∧ e.what.forKey = key p l ∧
  (e.what.giver = i.b.x.m.old ∨ (u = true ∧ ∃ z, p.third = some z ∧ z.transfer = e))

theorem applies_iff (i p u a l e) :
    ((mark i p u e).time.through i.b.t = true ∧ Qualifies (obligationFor i p a l) (mark i p u e))
      ↔ Applies i p u l e := by
  have eq : (i.b.x.m.old = if covers p u e then i.b.x.m.old else e.what.giver) ↔
      (e.what.giver = i.b.x.m.old ∨ (u = true ∧ ∃ z, p.third = some z ∧ z.transfer = e)) := by
    cases k : p.third with
    | none => simp [covers,k,Option.any,eq_comm]
    | some z =>
      by_cases h : z.transfer = e <;> cases u <;> simp [covers,k,Option.any,h] <;> exact eq_comm
  simp only [mark,Qualifies,obligationFor,Owes,eq,Applies,Inflow,true_and,and_true]
  exact ⟨fun ⟨t,d,k,⟨g,r,o⟩,n⟩ => ⟨⟨d,r.symm,o.symm,t,n⟩,k,g⟩,
    fun ⟨⟨d,r,o,t,n⟩,k,g⟩ => ⟨t,d,k,⟨g,r.symm,o.symm⟩,n⟩⟩

structure Line where
  money : Nat
  applied : Nat
  account : Account
  deriving DecidableEq, Repr

def observed (i : Inventory) (p : Routing) (l : Head) (es : Entries) :=
  Return.sum (fun e => if incoming i e && e.what.forKey == key p l then e.what.units else 0) es

def post (i : Inventory) (p : Routing) (u : Bool) (a : Basis) (l : Head) : Line :=
  let b := obligationFor i p a l
  let n := volume b i.b.t (journal i p u)
  ⟨observed i p l i.b.s.entries,n,settle (face a l) n⟩

def Posted (i : Inventory) (p : Routing) (u : Bool) (a : Basis) (l : Head) (x : Line) :=
  x.money = observed i p l i.b.s.entries ∧
  Received (obligationFor i p a l) i.b.t (journal i p u) x.applied ∧
  Balances (face a l) x.applied x.account

theorem post_iff (i p u a l x) : post i p u a l = x ↔ Posted i p u a l x := by
  cases x
  simp only [post,Posted,Line.mk.injEq,← received_iff,← settle_iff]
  exact ⟨fun ⟨h,j,k⟩ => ⟨h.symm,j,j ▸ k⟩,fun ⟨h,j,k⟩ => ⟨h.symm,j,j.symm ▸ k⟩⟩

structure Statement where
  claim : Basis
  back : Line
  interest : Line
  other : Line
  deriving DecidableEq, Repr

def Statement.line (s : Statement) : Head → Line
  | .price => s.back
  | .interest => s.interest
  | .furtherLoss => s.other

def Statement.lossLeft (s : Statement) := s.interest.account.openAmount + s.other.account.openAmount
def Statement.net (s : Statement) := s.back.account.openAmount + s.lossLeft

def run (i : Inventory) (v : Return.Test) (p : Routing) (u : Bool) : Option Statement := do
  let a ← basis i v
  if checkRoute i p u then
    some ⟨a,post i p u a .price,post i p u a .interest,post i p u a .furtherLoss⟩
  else none

def Correct (i : Inventory) (v : Return.Test) (p : Routing) (u : Bool) (s : Statement) :=
  Founded i v s.claim ∧ Route i p u ∧ ∀ l, Posted i p u s.claim l (s.line l)

theorem run_iff (i v p u s) : run i v p u = some s ↔ Correct i v p u s := by
  simp only [run,bind,Option.bind_eq_some]
  constructor
  · rintro ⟨a,h,k⟩
    split at k
    · rename_i r
      cases k
      refine ⟨(basis_iff ..).mp h,(route_iff ..).mp r,fun l => (post_iff ..).mp ?_⟩
      cases l <;> rfl
    contradiction
  · rintro ⟨h,k,all⟩
    refine ⟨_,(basis_iff ..).mpr h,?_⟩
    rw [if_pos ((route_iff ..).mpr k),(post_iff ..).mpr (all .price),
      (post_iff ..).mpr (all .interest),(post_iff ..).mpr (all .furtherLoss)]
    rfl

theorem no_run_iff (i v p u) : run i v p u = none ↔ ¬ Admissible i v ∨ ¬ Route i p u := by
  by_cases ok : Admissible i v
  · obtain ⟨a,h⟩ := (existence ..).mpr ok
    simp [run,h,ok,route_iff]
  · simp [run,(refused_iff ..).mpr ok,ok]

def outcomes (i : Inventory) (v : Return.Test) (p : Routing) :=
  [false,true].filterMap fun u => (run i v p u).map (fun s => (u,s))

theorem outcomes_iff (i v p u s) :
    (u,s) ∈ outcomes i v p ↔ Correct i v p u s := by
  rw [← run_iff]
  cases u <;> cases a : run i v p false <;> cases b : run i v p true <;>
    simp [outcomes,List.filterMap,a,b,eq_comm]


theorem key_unique {i p} (h : Separated i p) {l m : Head}
    (eq : key p l = key p m) : l = m := by
  obtain ⟨a,b,c,_⟩ := h
  cases l <;> cases m <;> simp [key,a,b,c,Ne.symm a,Ne.symm b,Ne.symm c] at eq ⊢

theorem no_double {i v p u s} (h : Correct i v p u s)
    {e e' : Item Delivery} (j : e ∈ i.b.s.entries) (k : e' ∈ i.b.s.entries)
    (id : e.uid = e'.uid) {l m} (a : Applies i p u l e) (b : Applies i p u m e') :
    e = e' ∧ l = m := by
  have same := Trace.unique_id h.1.1.2.2.1.2.2.2.2.2.2.2.2.1 j k id
  subst e'
  exact ⟨rfl,key_unique h.2.1.1 (a.2.1.symm.trans b.2.1)⟩



theorem same_key {i v p u s} (h : Correct i v p u s)
    {e e' : Item Delivery} (j : e ∈ i.b.s.entries) (k : e' ∈ i.b.s.entries)
    (id : e.uid = e'.uid) {l m u'} (a : Applies i p u l e) (b : Applies i p u' m e') :
    l = m := by
  have same := Trace.unique_id h.1.1.2.2.1.2.2.2.2.2.2.2.2.1 j k id
  subst e'
  exact key_unique h.2.1.1 (a.2.1.symm.trans b.2.1)

theorem separate_outlay {i v p u s} (h : Correct i v p u s)
    {e l} (j : e ∈ i.b.s.entries) (a : Applies i p u l e) :
    e.uid ∉ (inventoryRows i).map Return.Cost.id ∧ e.uid ∉ i.b.ps.map Item.uid := by
  obtain ⟨⟨f,_,d,_⟩,_⟩ := h.1
  obtain ⟨q,b⟩ := f.1
  have uniq := d.2.2.2.2.2.2.2.2.1
  have notLoan : i.f.loan.issue.deal ≠ i.b.x.contract := by
    have ne := b.2.2.1
    obtain ⟨n,k⟩ : ∃ n, n ∈ i.ns := by
      cases eq : i.ns with
      | nil => contradiction
      | cons n _ => exact ⟨n,by simp⟩
    obtain ⟨z,m⟩ := (f.2.1.2.2.2 n k).1
    obtain ⟨o,_,_,_,_,_,_,diff,_⟩ := (money_iff ..).mp m
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := o
    rw [← (b.2.2.2.2.1 n k).1]
    exact diff
  constructor
  · intro id
    obtain ⟨x,k,eq⟩ := List.mem_map.mp id
    rcases Joint.append.mp k with k|k
    · obtain ⟨n,m,rfl⟩ := List.mem_map.mp k
      have row := (exact_rows b _).mp ⟨n,m,rfl⟩
      have same := Trace.unique_id uniq row.1 j eq
      exact notLoan (row.2.1.symm.trans (same.symm ▸ a.1.1))
    · obtain ⟨w,m,rfl⟩ := List.mem_map.mp k
      have row := (exact_service d _).mp ⟨w,m,rfl⟩
      have same := Trace.unique_id uniq row.1 j eq
      exact d.2.1 (row.2.1.symm.trans (same.symm ▸ a.1.1))
  · intro id
    obtain ⟨x,k,eq⟩ := List.mem_map.mp id
    have same := Trace.unique_id uniq (b.2.2.2.2.2.2.1 x k) j eq
    subst x
    have t := f.2.2.1
    cases termEq : term i.b.x with
    | none =>
      simp only [valid,termEq,Bool.and_eq_true] at t
      cases es : i.b.ps <;> simp [es,List.isEmpty] at k t
    | some z =>
      simp only [valid,termEq,Bool.and_eq_true,entries_iff] at t
      have bad := a.2.1.symm.trans (((t.2.2.2.2.1 e k).2.2.2.2.1).trans
        (reversed _ _ termEq).2.2.2.1)
      obtain ⟨_,_,_,x,y,z⟩ := h.2.1.1
      cases l <;> first | exact x bad | exact y bad | exact z bad

theorem money_bound {i p u a l x} (h : Posted i p u a l x) : x.applied ≤ x.money := by
  rw [h.1,← (received_iff ..).mpr h.2.1]
  unfold observed journal
  generalize i.b.s.entries = es
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    rw [List.map_cons,volume,Return.sum]
    apply Nat.add_le_add _ ih
    split
    · rename_i q
      rw [direct_iff,applies_iff] at q
      rw [if_pos (Bool.and_eq_true .. |>.mpr
        ⟨(incoming_iff ..).mpr q.1,(beq_iff_eq ..).mpr q.2.1⟩)]
      exact Nat.le_refl _
    · exact Nat.zero_le _

def incomingTotal (i : Inventory) (es : Entries) :=
  Return.sum (fun e => if incoming i e then e.what.units else 0) es

def unassigned (i : Inventory) (p : Routing) (es : Entries) :=
  Return.sum (fun e => if incoming i e && !assigned p e then e.what.units else 0) es

theorem partition {i p} (h : Separated i p) (es) :
    observed i p .price es + observed i p .interest es + observed i p .furtherLoss es +
      unassigned i p es = incomingTotal i es := by
  unfold observed unassigned incomingTotal
  obtain ⟨a,b,c,_⟩ := h
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [Return.sum,key,assigned] at ih ⊢
    by_cases x : e.what.forKey = p.back
    · simp [x,a,b] at *; omega
    by_cases y : e.what.forKey = p.fee
    · simp [y,Ne.symm a,c] at *; omega
    by_cases z : e.what.forKey = p.extra
    · simp [z,Ne.symm b,Ne.symm c] at *; omega
    simp [x,y,z] at *; omega

theorem movements {i v p u s} (h : Correct i v p u s) :
    s.back.money + s.interest.money + s.other.money + unassigned i p i.b.s.entries =
      incomingTotal i i.b.s.entries ∧
    ∀ l, (s.line l).account.credited ≤ (s.line l).applied ∧
      (s.line l).applied ≤ (s.line l).money ∧
      (s.line l).account.credited + (s.line l).account.extra = (s.line l).applied := by
  constructor
  · have x := (h.2.2 .price).1
    have y := (h.2.2 .interest).1
    have z := (h.2.2 .furtherLoss).1
    simp only [Statement.line] at x y z
    rw [x,y,z,partition h.2.1.1]
  · intro l
    have k := h.2.2 l
    have eq := k.2.2.2.1
    exact ⟨by omega,money_bound k,eq⟩



theorem conservation {i v p u s} (h : Correct i v p u s) :
    (∀ l, (s.line l).account.credited + (s.line l).account.openAmount = face s.claim l) ∧
    overlap i ≤ s.claim.refund ∧
    s.lossLeft + s.interest.account.credited + s.other.account.credited +
      overlap i + Return.sum Need.anyway i.ns + Return.sum Voucher.anyway i.docs =
      gross i.b i.f + servicePaid i ∧
    s.net + s.back.account.credited + s.interest.account.credited + s.other.account.credited =
      s.claim.refund + s.claim.damage := by
  have amounts (l) := (h.2.2 l).2.2.1
  obtain ⟨⟨_,_,_,_,cap⟩,_,_,_,r,n,o⟩ := h.1
  have back := amounts .price
  have fee := amounts .interest
  have other := amounts .furtherLoss
  refine ⟨amounts,r.symm ▸ cap,?_⟩
  simp only [Statement.net,Statement.lossLeft,Basis.damage,Statement.line,face,overlap] at *
  constructor <;> omega

theorem exhausted {i v p u s} (h : Correct i v p u s) (l) :
    (s.line l).account.openAmount = 0 ↔ face s.claim l ≤ (s.line l).applied := by
  rw [← (settle_iff ..).mpr (h.2.2 l).2.2,exhausted_iff]

theorem same_history {i v p u s} (h : run i v p u = some s) :
    relief i.b i.f i.ns v =
      some ⟨s.claim.claimant,s.claim.against,s.claim.refund,some s.claim.finance⟩ ∧
    audit i v = some (.invalid (.due s.claim.refund s.claim.damage)) ∧
    (∀ l, Dogma.balance (obligationFor i p s.claim l) i.b.t (journal i p u) =
      (s.line l).account) := by
  have ok := (run_iff ..).mp h
  exact ⟨((old_iff ..).mp ((basis_iff ..).mpr ok.1)).1,audit_due ok.1,
    fun l => (balance_iff ..).mpr ⟨_,(ok.2.2 l).2⟩⟩

theorem unique_answer {i v p u s t} (x : Correct i v p u s) (y : Correct i v p u t) :
    s = t := Option.some.inj (((run_iff ..).mpr x).symm.trans ((run_iff ..).mpr y))




theorem price_only {i : Inventory} (missing : ¬ Facts i.b i.f i.ns)
    (sale : (denomination i.b.x).isSome = true) (ground : answer i.b.x i.b.u i.b.seen = .yes)
    (v c d r l) :
    relief i.b i.f i.ns v = some ⟨c,d,r,l⟩ ↔
    c = i.b.x.m.next ∧ d = i.b.x.m.old ∧ priceSafe i.b = true ∧
    valid i.b.x i.b.t i.b.ps = true ∧ i.b.t.through i.b.seen = true ∧ v = .list ∧
    r = paid i.b.x i.b.t i.b.ps ∧ l = none := by
  have no : assess i.b i.f i.ns v = none := by
    cases h : assess i.b i.f i.ns v with
    | none => rfl
    | some a => exact (missing ((available_iff _ _ _ v).mp (by rw [h]; rfl))).elim
  rw [Receipts.refund_iff sale ground,no]
  rfl



theorem route_refusal {i v} (ok : Admissible i v) (p u) :
    run i v p u = none ↔ ¬ Separated i p ∨ ¬ AuthorityFits i p u ∨
      ¬ (∀ e ∈ i.b.s.entries, Later i p e) := by
  have split (a b : Prop) (t : Bool) (k : t = true ↔ a) :
      ¬ (a ∧ b) ↔ ¬a ∨ ¬b := by
    rw [← k]
    cases t <;> simp
  rw [no_run_iff,or_iff_right (not_not_intro ok),Route,
    split _ _ (distinctKeys i p) (by simp [distinctKeys,Separated,and_assoc]),
    split _ _ _ (authority_iff i p u)]

theorem zero_iff {i v p u s} (h : Correct i v p u s) :
    s.net = 0 ↔ s.claim.refund ≤ s.back.applied ∧ s.claim.finance ≤ s.interest.applied ∧
      s.claim.other ≤ s.other.applied := by
  have a := exhausted h .price
  have b := exhausted h .interest
  have c := exhausted h .furtherLoss
  simp only [Statement.net,Statement.lossLeft,face,Statement.line] at *
  omega

end Dogma.Cession.Exchange.ReturnAndLoss

import Dogma.MeansSeveral
import Dogma.OffsetEntry
import Dogma.OffsetLocalPayment
set_option autoImplicit false




namespace Dogma.Secondary.Means.Instant.SeparateActs
open Offset Several



inductive Clause where
  | each
  | single
  | aggregate (limit : Nat)
  deriving DecidableEq, Repr

structure Input where
  file : File
  clause : Key → Clause

  opening : String → Nat


  funding : Key → Option String := fun _ => none

def supported (i : Input) : Way → Bool
  | .bank _ => true
  | .net d =>
    let hit := d.ban.contract == .yes && targets d
    match i.clause d.opposite.b.key with
    | .each => true
    | .single => hit
    | .aggregate k => hit && k == d.ban.scope.above

theorem singleScope (i : Input) (d : Facts)
    (h : i.clause d.opposite.b.key = .single) :
    supported i (.net d) = true ↔ d.ban.contract = .yes ∧
      (d.ban.scope.byParty = none ∨ d.ban.scope.byParty = some d.principal.b.creditor) ∧
      (d.ban.scope.onClaim = none ∨ d.ban.scope.onClaim = some d.principal.b.key ∨
       d.ban.scope.onClaim = some d.opposite.b.key) := by
  simp [supported,h,targets,Option.isNone_iff_eq_none,or_assoc]



def permits (c : Clause) (spent n : Nat) : Bool :=
  match c with
  | .each => true
  | .single => spent == 0
  | .aggregate k => decide (spent+n ≤ k)

def adjust (i : Input) (s : Register.Ledger) : Register.Change → Register.Change
  | .net id a b n =>
    if permits (i.clause b) (s.offset b) n then .net id a b n else .stop id
  | c => c

def post (i : Input) (s : Register.Ledger) (e : Register.Event) :=
  (Register.step i.file.book (policy i.file.law) s e).map (adjust i s)

theorem postedNet (i : Input) (s : Register.Ledger) (e : Register.Event)
    (id a b n : Nat) :
    post i s e = some (.net id a b n) ↔
      Register.step i.file.book (policy i.file.law) s e = some (.net id a b n) ∧
      permits (i.clause b) (s.offset b) n = true := by
  rw [post,Option.map_eq_some']
  constructor
  · rintro ⟨c,h,y⟩
    cases c <;> simp only [adjust] at y <;> try contradiction
    split at y
    · cases y
      exact ⟨h,by assumption⟩
    · contradiction
  · rintro ⟨h,r⟩
    exact ⟨_,h,by simp [adjust,r]⟩



theorem stopped_iff {i : Input} {s : Register.Ledger} {e : Register.Event}
    {id a b n : Nat}
    (ok : Register.step i.file.book (policy i.file.law) s e = some (.net id a b n)) :
    post i s e = some (.stop id) ↔
      (i.clause b = .single ∧ 0 < s.offset b) ∨
      ∃ top, i.clause b = .aggregate top ∧ top < s.offset b + n := by
  simp only [post,ok,Option.map,adjust]
  cases i.clause b <;> simp [permits] <;> omega

theorem postedCash (i : Input) (s : Register.Ledger) (e : Register.Event)
    (a n : Nat) :
    post i s e = some (.paid a n) ↔
      Register.step i.file.book (policy i.file.law) s e = some (.paid a n) := by
  rw [post,Option.map_eq_some']
  constructor
  · rintro ⟨c,h,y⟩
    cases c <;> simp only [adjust] at y <;> try contradiction
    · cases y; exact h
    · split at y <;> contradiction
  · exact fun h => ⟨_,h,rfl⟩

theorem safePost {i : Input} {s : Register.Ledger} {e : Register.Event} {c : Register.Change}
    (ok : post i s e = some c) : Register.safe i.file.book s c = true := by
  obtain ⟨delta,h,rfl⟩ := Option.map_eq_some'.mp ok
  have q := ((Register.step_iff ..).mp h).2
  cases delta <;> try exact q
  simp only [adjust]
  split
  · exact q
  · simp only [Register.safe,Bool.and_eq_true] at q
    exact q.1.1.1

def replay (i : Input) : Register.Ledger → List Register.Event → Option Register.Ledger
  | s, [] => some s
  | s, e::es => (post i s e).bind fun c => replay i (Register.apply s c) es

inductive Path (i : Input) : Register.Ledger → List Register.Event → Register.Ledger → Prop where
  | nil (s) : Path i s [] s
  | cons {s e es c u} (step : post i s e = some c)
      (rest : Path i (Register.apply s c) es u) : Path i s (e::es) u

theorem replay_iff (i : Input) (s : Register.Ledger) (es : List Register.Event)
    (u : Register.Ledger) : replay i s es = some u ↔ Path i s es u := by
  induction es generalizing s with
  | nil =>
    constructor
    · intro h; cases Option.some.inj h; exact .nil _
    · intro h; cases h; rfl
  | cons e es ih =>
    rw [replay,Option.bind_eq_some]
    constructor
    · rintro ⟨c,h,r⟩; exact .cons h ((ih _).mp r)
    · intro h; cases h with | cons h r => exact ⟨_,h,(ih _).mpr r⟩

theorem unchanged (i : Input) (free : ∀ k, i.clause k = .each)
    (s : Register.Ledger) (es : List Register.Event) :
    replay i s es = Register.run i.file.book (policy i.file.law) s es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    have eq : adjust i s = id := by
      funext c
      cases c <;> simp [adjust,free,permits]
    simp [replay,post,eq,Register.run,ih]

theorem progress {i : Input} {s z : Register.Ledger} {es : List Register.Event}
    (p : Path i s es z) (key : Key) :
    (Register.Lawful i.file.book s → Register.Lawful i.file.book z) ∧
    s.offset key ≤ z.offset key ∧ (s.seen key = true → z.seen key = true) := by
  induction p with
  | nil => exact ⟨id,Nat.le_refl _,id⟩
  | @cons s _ _ c _ h _ ih =>
    have m := Register.increases s c key
    exact ⟨fun ok => ih.1 (Register.safePost ok (safePost h)),
      Nat.le_trans m.2.1 ih.2.1,fun f => ih.2.2 (m.2.2 f)⟩



theorem noReuse {i : Input} {s z : Register.Ledger} {e u : Register.Event}
    {id a b n j x y m : Nat} {es : List Register.Event}
    (first : post i s e = some (.net id a b n))
    (between : Path i (Register.apply s (.net id a b n)) es z)
    (again : post i z u = some (.net j x y m)) :
    j ≠ id ∧ (y = b → i.clause b ≠ .single) := by
  have p := Register.balanced ((postedNet ..).mp first).1
  obtain ⟨step,h⟩ := (postedNet ..).mp again
  constructor
  · intro eq; subst j
    have seen := (progress between id).2.2 p.2.2.2.1
    rw [(Register.balanced step).2.2.1] at seen
    contradiction
  · rintro rfl one
    have le := (progress between y).2.1
    rw [p.2.2.2.2.2.1] at le
    simp [permits,one] at h
    have := p.1
    omega


def transfer (i : Input) (fund : Option String) (e : Register.Event) :=
  match e.what with
  | .delivery _ _ => 0
  | .payment m =>
    if m.forKey = i.file.main.b.key ∧ i.funding e.uid = fund then m.units else 0

def cash (i : Input) (g : Option String) :=
  sumBy (transfer i g) i.file.inventory.posted

def offsets (s : Register.Ledger) (g : Pool) :=
  sumBy (fun r : Entry => match r.way with
    | .net d => s.offset d.opposite.b.key
    | .bank _ => 0) g.rows

def spent (i : Input) (s : Register.Ledger) (g : Pool) :=
  cash i (some g.fund) + offsets s g





def audit (i : Input) (s : Register.Ledger) :=
  let gs := i.file.inventory.pools
  let a := i.file.main.b.key
  i.file.roster.all (supported i) &&
  s.offset a == sumBy (offsets s) gs &&
  s.money a == cash i none + sumBy (fun g => cash i (some g.fund)) gs &&
  gs.all fun g =>
    i.opening g.fund == g.budget + spent i s g &&
    g.rows.all fun r => decide (capacity i.file s r.way ≤ i.opening g.fund)

structure Reconciled (i : Input) (s : Register.Ledger) : Prop where
  scope : ∀ w ∈ i.file.roster, supported i w = true
  net : s.offset i.file.main.b.key = sumBy (offsets s) i.file.inventory.pools
  money : s.money i.file.main.b.key =
    cash i none + sumBy (fun g => cash i (some g.fund)) i.file.inventory.pools
  funds : ∀ g ∈ i.file.inventory.pools, i.opening g.fund = g.budget + spent i s g ∧
    ∀ r ∈ g.rows, capacity i.file s r.way ≤ i.opening g.fund

theorem audit_iff (i : Input) (s : Register.Ledger) :
    audit i s = true ↔ Reconciled i s := by
  simp only [audit,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,decide_eq_true_eq,and_assoc]
  constructor
  · rintro ⟨a,b,c,d⟩; exact ⟨a,b,c,d⟩
  · rintro ⟨a,b,c,d⟩; exact ⟨a,b,c,d⟩



theorem delivery_iff (i : Input) (s : Register.Ledger) (e : Register.Event)
    (id a b n : Nat) :
    post i s e = some (.net id a b n) ↔
      permits (i.clause b) (s.offset b) n = true ∧
      Register.safe i.file.book s (.net id a b n) = true ∧
      ∃ k who c f, e.what = .delivery k who ∧ i.file.book.copies k = some c ∧
        i.file.book.acts c.act = some f ∧
        Register.Recorded i.file.book f.d.active f.bornActive ∧
        Register.Recorded i.file.book f.d.passive f.bornPassive ∧
        Register.Audit.Mandate.Founded (policy i.file.law) s e c who f id a b n := by
  rw [postedNet,Register.step_iff]
  constructor
  · rintro ⟨⟨h,safe⟩,ok⟩
    cases x : e.what with
    | payment m =>
      simp only [Register.inspect,x,Register.cash_iff] at h
      obtain ⟨_,_,_,_,_,_,_,_,bad⟩ := h
      contradiction
    | delivery k who =>
      simp only [Register.inspect,x,Register.delivered_iff,Register.Audit.Mandate.net_iff] at h
      obtain ⟨c,f,p,q,r,t,w⟩ := h
      exact ⟨ok,safe,k,who,c,f,rfl,p,q,r,t,w⟩
  · rintro ⟨ok,safe,k,who,c,f,x,h⟩
    refine ⟨⟨?_,safe⟩,ok⟩
    simp only [Register.inspect,x,Register.delivered_iff,Register.Audit.Mandate.net_iff]
    exact ⟨c,f,h⟩



theorem transfer_iff (i : Input) (s : Register.Ledger) (e : Register.Event)
    (a n : Nat) :
    post i s e = some (.paid a n) ↔
      Register.within i.file.book s a n = true ∧
      ∃ m c t, e.what = .payment m ∧ m.forKey = a ∧ m.units = n ∧
        i.file.book.rights a = some c ∧ i.file.book.born a = some t ∧
        Register.Recorded i.file.book c t ∧ t.through e.time = true ∧
        Qualifies c.b ⟨e.uid,e.deal,e.time,m⟩ ∧ n ≤ Register.room s c := by
  rw [postedCash,Register.step_iff]
  constructor
  · rintro ⟨h,safe⟩
    cases x : e.what with
    | delivery k who =>
      simp only [Register.inspect,x,Register.delivered_iff] at h
      obtain ⟨_,_,_,_,_,_,bad⟩ := h
      exact (Register.Audit.Catalog.different _ _ _ _ _ _ _ _ bad).elim
    | payment m =>
      simp only [Register.inspect,x,Register.cash_iff] at h
      obtain ⟨c,t,r,b,k,l,p,u,eq⟩ := h
      cases eq
      exact ⟨safe,m,c,t,rfl,rfl,rfl,r,b,k,l,p,u⟩
  · rintro ⟨safe,m,c,t,x,rfl,rfl,p⟩
    refine ⟨?_,safe⟩
    simp only [Register.inspect,x,Register.cash_iff]
    obtain ⟨rights,born,rec,day,q,le⟩ := p
    exact ⟨c,t,rights,born,rec,day,q,le,trivial⟩

end Dogma.Secondary.Means.Instant.SeparateActs

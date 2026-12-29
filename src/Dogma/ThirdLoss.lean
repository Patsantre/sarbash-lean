import Dogma.ThirdLossFunds






set_option autoImplicit false
namespace Dogma.ThirdLoss
open Competition Replacement

structure Receipts where
  seized : Option (Item Delivery) := none
  regular : Option (Item Delivery) := none
  junior : Option (Item Delivery) := none
  deriving Repr, DecidableEq

def Receipts.items (r : Receipts) := r.seized.toList ++ r.regular.toList ++ r.junior.toList

def amount (e : Option (Item Delivery)) := (e.map (·.what.units)).getD 0

def Receipts.money (r : Receipts) : Award :=
  ⟨amount r.regular,amount r.seized + amount r.junior⟩

def marks (x : File) (r : Receipts) :=
  stamp x.root.f.act :: (x.prior.map Event.mark ++ stamp x.use :: r.items.map stamp)

def ordered (x : File) (r : Receipts) :=
  Trace.ordered (marks x r) && r.items.all (fun e => x.close.through e.time)

def Ordered (x : File) (r : Receipts) :=
  Trace.Admissible (marks x r) ∧ ∀ e ∈ r.items, x.close.through e.time = true

theorem ordered_iff (x r) : ordered x r = true ↔ Ordered x r := by
  simp only [ordered,Ordered,Bool.and_eq_true,Trace.ordered_iff,List.all_eq_true]

def matchesCash (b : Bond) (x : Option (Item Delivery)) (n : Nat) :=
  x.all b.direct && amount x == n

def Receipt (b : Bond) (x : Option (Item Delivery)) (n : Nat) :=
  (x = none ∧ n = 0) ∨ ∃ d, x = some d ∧ Qualifies b d ∧ d.what.units = n

theorem matchesCash_iff (b x n) : matchesCash b x n = true ↔ Receipt b x n := by
  cases x <;> simp [matchesCash,amount,Option.all,Receipt,direct_iff,eq_comm (a := n)]

structure Record where
  part : Portion
  seats : Seats
  stock : Funds
  actual : Allocation
  control : Allocation
  deriving Repr, DecidableEq

def reconciled (o : Origin) (r : Receipts) (z : Record) :=
  matchesCash (bond o z.seats .third) r.seized z.stock.diverted &&
  matchesCash (bond o z.seats .original) r.regular z.actual.drawn.old &&
  matchesCash (bond o z.seats .third) r.junior z.actual.drawn.fresh

def Reconciled (o : Origin) (r : Receipts) (z : Record) :=
  Receipt (bond o z.seats .third) r.seized z.stock.diverted ∧
  Receipt (bond o z.seats .original) r.regular z.actual.drawn.old ∧
  Receipt (bond o z.seats .third) r.junior z.actual.drawn.fresh

theorem reconciled_iff (o r z) : reconciled o r z = true ↔ Reconciled o r z := by
  simp only [reconciled,Reconciled,Bool.and_eq_true,matchesCash_iff,and_assoc]

def audit (v : Voice) (x : File) (r : Receipts) : Option Record := do
  let p ← initial v x.root
  let s ← walk x.root (start p) x.prior
  let f ← funds v x p s
  let z : Record := ⟨p,s,f,allocate s.live f.pool x.quota f.diverted,
      allocate s.live f.baseline x.quota 0⟩
  if ordered x r && identified x s && reconciled x.root r z then some z else none

structure HistoryLaw (v : Voice) (x : File) (r : Receipts) (z : Record) : Prop where
  issued : Initial v x.root z.part
  time : Ordered x r
  chain : History x.root (start z.part) x.prior z.seats
  actor : Identified x z.seats
  source : Sources v x z.part z.seats z.stock
  actual : AllocationLaw z.seats.live z.stock.pool x.quota z.stock.diverted z.actual
  control : AllocationLaw z.seats.live z.stock.baseline x.quota 0 z.control
  payments : Reconciled x.root r z

theorem audit_iff (v x r z) : audit v x r = some z ↔ HistoryLaw v x r z := by
  simp only [audit,bind,Option.bind_eq_some,initial_iff,walk_iff]
  constructor
  · rintro ⟨p,i,s,c,f,h,a⟩
    split at a
    · next ok =>
      simp only [Bool.and_eq_true,ordered_iff,identified_iff,reconciled_iff] at ok
      obtain ⟨⟨t,g⟩,k⟩ := ok
      have src := (funds_iff _ _ _ _ _ g).mp h
      cases a
      exact ⟨i,t,c,g,src,(allocate_iff _ _ _ _ _ (bounds g src).2).mp rfl,
        (allocate_iff _ _ _ _ _ (Nat.zero_le _)).mp rfl,k⟩
    contradiction
  · rcases z with ⟨p,s,f,a,b⟩
    rintro ⟨i,t,c,g,src,l,m,k⟩
    have left := (allocate_iff _ _ _ _ _ (bounds g src).2).mpr l
    have right := (allocate_iff _ _ _ _ _ (Nat.zero_le _)).mpr m
    change allocate s.live f.pool x.quota f.diverted = a at left
    change allocate s.live f.baseline x.quota 0 = b at right
    refine ⟨p,i,s,c,f,(funds_iff _ _ _ _ _ g).mpr src,?_⟩
    rw [left,right]
    exact if_pos (by simp only [Bool.and_eq_true,ordered_iff,identified_iff,reconciled_iff]
                     exact ⟨⟨t,g⟩,k⟩)

variable {v : Voice} {x : File} {r : Receipts} {z : Record}

theorem paid (h : HistoryLaw v x r z) :
    amount r.seized = z.stock.diverted ∧ r.money.old = z.actual.drawn.old ∧
    amount r.junior = z.actual.drawn.fresh := by
  have ok := (reconciled_iff ..).mpr h.payments
  simp only [reconciled,matchesCash,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1.2,ok.1.2.2,ok.2.2⟩



theorem ledger (h : HistoryLaw v x r z) :
    paidTo .original x.prior + r.money.old + z.actual.balance.original = z.part.remaining ∧
    paidTo .third x.prior + r.money.fresh + z.actual.balance.successor = z.part.acquired.units ∧
    r.money.old + r.money.fresh ≤ z.stock.baseline ∧
    z.part.remaining + x.root.f.paid = x.root.f.bond.units := by
  have o := conserved h.chain .original
  have t := conserved h.chain .third
  simp only [Seats.units,start,CreditSafeguard.rights] at o t
  obtain ⟨u,w,y⟩ := paid h
  have k := bounds h.actor h.source
  have q := (no_double_draw _ _ _ _ _ k.2 h.actual).1
  obtain ⟨a,b⟩ := h.actual.2.2
  have e : r.money.fresh = z.stock.diverted + z.actual.drawn.fresh := by
    simp only [Receipts.money,u,y]
  obtain ⟨_,_,_,_,_,_,d,_⟩ := h.issued.1
  exact ⟨by omega,by omega,by omega,d⟩

def Record.lost (z : Record) := z.control.drawn.old - z.actual.drawn.old
def Record.risk (z : Record) := z.control.full.old - z.actual.full.old

theorem losses (h : HistoryLaw v x r z) :
    r.money.old + z.lost = z.control.drawn.old ∧
    z.actual.full.old + z.risk = z.control.full.old ∧
    z.control.balance.original + z.lost = z.actual.balance.original ∧
    z.lost ≤ z.risk ∧ z.risk ≤ z.stock.baseline - z.stock.pool := by
  obtain ⟨u,w⟩ := bounds h.actor h.source
  obtain ⟨_,_,_,a,b⟩ := no_double_draw _ _ _ _ _ w h.actual
  obtain ⟨_,_,_,c,d⟩ := no_double_draw _ _ _ _ _ (Nat.zero_le _) h.control
  have cash := (paid h).2.1
  have e := h.actual.2.2.1
  have f := h.control.2.2.1
  unfold Record.lost Record.risk
  omega


def Reachable (s : Seats) (pool n : Nat) := n ≤ s.live.original ∧ n ≤ pool

theorem missing_iff (h : HistoryLaw v x r z) (n : Nat) :
    (Reachable z.seats z.stock.baseline n ∧ ¬ Reachable z.seats z.stock.pool n) ↔
    z.actual.full.old < n ∧ n ≤ z.actual.full.old + z.risk := by
  have a := (no_double_draw _ _ _ _ _ (bounds h.actor h.source).2 h.actual).2.2.2.1
  have b := (no_double_draw _ _ _ _ _ (Nat.zero_le _) h.control).2.2.2.1
  have l := (losses h).2.1
  unfold Reachable
  omega



structure Scope where
  protectsSuccessor : Bool
  bindsSuccessor : Bool
  deriving Repr, DecidableEq

inductive Test where
  | receipts
  | opportunity
  | material (tolerance : Nat)
  | interests
  | relative
  deriving Repr, DecidableEq

inductive Remedy where
  | unspecified
  | prevent
  | redirect
  deriving Repr, DecidableEq

structure Rule where
  voice : Voice
  scope : Scope
  test : Test
  remedy : Remedy
  deriving Repr, DecidableEq

def coveredBy (a : Scope) (z : Record) :=
  (a.protectsSuccessor || z.seats.holder == z.part.predecessor) &&
  (a.bindsSuccessor || z.seats.actor == z.part.acquired.creditor)

def Within (a : Scope) (z : Record) :=
  (a.protectsSuccessor = true ∨ z.seats.holder = z.part.predecessor) ∧
  (a.bindsSuccessor = true ∨ z.seats.actor = z.part.acquired.creditor)

theorem covered_iff (a z) : coveredBy a z = true ↔ Within a z := by
  simp only [coveredBy,Within,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq]

def detects (z : Record) (r : Receipts) : Test → Bool
  | .receipts => decide (0 < z.lost)
  | .opportunity => decide (0 < z.risk)
  | .material n => decide (n < z.risk)
  | .interests => decide (0 < z.risk) || z.stock.exposed
  | .relative => !faithful .ratio z.seats.live (r.money.old + r.money.fresh) r.money

def LostOption (z : Record) :=
  ∃ n, Reachable z.seats z.stock.baseline n ∧ ¬ Reachable z.seats z.stock.pool n

def Harm (z : Record) (r : Receipts) : Test → Prop
  | .receipts => r.money.old < z.control.drawn.old
  | .opportunity => LostOption z
  | .material n => z.actual.full.old + n < z.control.full.old
  | .interests => LostOption z ∨ z.stock.exposed = true
  | .relative => r.money.old * z.seats.live.successor < r.money.fresh * z.seats.live.original

theorem detects_iff (h : HistoryLaw v x r z) (t : Test) :
    detects z r t = true ↔ Harm z r t := by
  have bal := losses h
  have gap : 0 < z.risk ↔ LostOption z := by
    constructor
    · intro a
      exact ⟨z.control.full.old,(missing_iff h _).mpr (by omega)⟩
    · rintro ⟨n,a⟩
      have := (missing_iff h n).mp a
      omega
  cases t with
  | relative => simp [detects,Harm,faithful]
  | _ =>
    simp only [detects,Harm,Bool.or_eq_true,decide_eq_true_eq,gap] <;>
      first | exact Iff.rfl | omega

inductive Verdict where | outside | unshown | barred
  deriving Repr, DecidableEq

def verdict (a : Rule) (r : Receipts) (z : Record) :=
  if coveredBy a.scope z then
    if detects z r a.test then Verdict.barred else .unshown
  else .outside

def Finding (a : Rule) (r : Receipts) (z : Record) : Verdict → Prop
  | .outside => ¬ Within a.scope z
  | .unshown => Within a.scope z ∧ ¬ Harm z r a.test
  | .barred => Within a.scope z ∧ Harm z r a.test

theorem verdict_iff (a : Rule) (h : HistoryLaw a.voice x r z) (d : Verdict) :
    verdict a r z = d ↔ Finding a r z d := by
  cases d <;> cases w : coveredBy a.scope z <;> cases t : detects z r a.test <;>
    simp [Finding,← covered_iff,← detects_iff h,verdict,w,t]





inductive Effect where
  | openQuestion
  | prevented (projected : Allocation)
  | redirected (units : Nat) (adjusted : Rights)
  deriving Repr, DecidableEq

def adjust (z : Record) (k : Nat) : Rights :=
  ⟨z.actual.balance.original - k,z.actual.balance.successor + k⟩

def effect (a : Remedy) (d : Verdict) (z : Record) : Effect :=
  match d,a with
  | .barred,.prevent => .prevented z.control
  | .barred,.redirect =>
    let k := min z.stock.diverted z.lost
    if 0 < k then .redirected k (adjust z k) else .openQuestion
  | _,_ => .openQuestion

def Consequence (a : Remedy) (d : Verdict) (z : Record) (e : Effect) : Prop :=
  match d,a with
  | .barred,.prevent => e = Effect.prevented z.control
  | .barred,.redirect =>
    ((z.stock.diverted = 0 ∨ z.lost = 0) ∧ e = Effect.openQuestion) ∨
    ∃ (k : Nat) (b : Rights), e = Effect.redirected k b ∧ 0 < k ∧ k ≤ z.stock.diverted ∧ k ≤ z.lost ∧
      (k = z.stock.diverted ∨ k = z.lost) ∧
      b.original + k = z.actual.balance.original ∧
      b.successor = z.actual.balance.successor + k
  | _,_ => e = Effect.openQuestion

theorem effect_iff (h : HistoryLaw v x r z) (a d e) :
    effect a d z = e ↔ Consequence a d z e := by
  cases d <;> cases a <;> simp only [effect,Consequence] <;> try exact eq_comm
  have bal := (losses h).2.2.1
  by_cases pos : 0 < min z.stock.diverted z.lost
  · rw [if_pos pos]
    constructor
    · rintro rfl
      right
      refine ⟨_,adjust z (min z.stock.diverted z.lost),rfl,pos,?_⟩
      simp only [adjust,and_true]
      omega
    · rintro (⟨a,_⟩ | ⟨n,⟨u,w⟩,rfl,_,l,i,m,b,c⟩)
      · omega
      · dsimp only at b c
        simp only [Effect.redirected.injEq,adjust,Rights.mk.injEq]
        omega
  · rw [if_neg pos]
    constructor
    · intro a; exact .inl ⟨by omega,a.symm⟩
    · rintro (⟨_,a⟩ | ⟨_,_,_,b,c,d,_⟩)
      · exact a.symm
      · omega

structure Answer where
  record : Record
  decision : Verdict
  result : Effect
  deriving Repr, DecidableEq

def evaluate (a : Rule) (x : File) (r : Receipts) : Option Answer :=
  (audit a.voice x r).bind fun z =>
    let d := verdict a r z
    some ⟨z,d,effect a.remedy d z⟩

def Permitted (a : Rule) (x : File) (r : Receipts) (b : Answer) :=
  HistoryLaw a.voice x r b.record ∧ Finding a r b.record b.decision ∧
    Consequence a.remedy b.decision b.record b.result

theorem evaluate_iff (a x r b) : evaluate a x r = some b ↔ Permitted a x r b := by
  rcases b with ⟨z,d,e⟩
  simp only [evaluate,Option.bind_eq_some,Option.some.injEq,Answer.mk.injEq,audit_iff,Permitted]
  constructor
  · rintro ⟨_,h,rfl,rfl,rfl⟩
    exact ⟨h,(verdict_iff a h _).mp rfl,(effect_iff h ..).mp rfl⟩
  · rintro ⟨h,u,w⟩
    have k := (verdict_iff a h _).mpr u
    exact ⟨z,h,rfl,k,by rw [k]; exact (effect_iff h ..).mpr w⟩

theorem refusal_iff (a x r) : evaluate a x r = none ↔ ¬ ∃ b, Permitted a x r b := by
  simp only [← evaluate_iff]
  cases evaluate a x r <;> simp

theorem barred_iff (a x r z) :
    (∃ e, evaluate a x r = some ⟨z,.barred,e⟩) ↔
      HistoryLaw a.voice x r z ∧ Within a.scope z ∧ Harm z r a.test := by
  simp only [evaluate_iff,Permitted,Finding]
  exact ⟨fun ⟨_,h,k,_⟩ => ⟨h,k⟩,
    fun ⟨h,k⟩ => ⟨_,h,k,(effect_iff h ..).mp rfl⟩⟩



def withoutUse (o : Origin) (s : Seats) (src : Source) (quota : Nat) : Option Allocation :=
  match o.lien,src with
  | some a,.auction m =>
    some (allocate s.live (min (a.amount.getD 0) (CreditSafeguard.best m.close m.bids)) quota 0)
  | none,.account _ n => some (allocate s.live n quota 0)
  | _,_ => none

theorem replay (h : HistoryLaw v x r z) :
    withoutUse x.root z.seats x.source x.quota = some z.control := by
  have g := h.source
  rw [← (allocate_iff _ _ _ _ _ (Nat.zero_le _)).mpr h.control]
  unfold withoutUse
  cases l : x.root.lien <;> cases a : x.source <;> cases e : x.use.what.act <;>
    simp only [Sources,l,a,e] at g <;> try contradiction
  · rw [g.2.2.1]
  · rw [g.2.2.1]
  · rw [g.1]
  · obtain ⟨_,_,_,_,price,top,eq⟩ := g
    rw [eq,(CreditSafeguard.top_iff ..).mp top |>.2]



theorem both_first (h : HistoryLaw v x r z) (no : z.stock.diverted = 0) :
    z.actual.full ∈ outcomes .originalFirst z.seats.live z.stock.pool ∧
    z.control.full ∈ outcomes .originalFirst z.seats.live z.stock.baseline ∧
    r.money ∈ outcomes .originalFirst z.seats.live (min z.stock.pool x.quota) ∧
    z.control.drawn ∈ outcomes .originalFirst z.seats.live (min z.stock.baseline x.quota) := by
  have a := h.actual
  have b := h.control
  have id : after z.seats.live ⟨0,0⟩ = z.seats.live := by simp [after]
  simp only [AllocationLaw,no,id,alone_iff] at a b
  have money : r.money = z.actual.drawn := by
    obtain ⟨u,w,y⟩ := paid h
    have f : r.money.fresh = z.actual.drawn.fresh := by simp [Receipts.money,u,y,no]
    exact (show ∀ a b : Award, a.old = b.old → a.fresh = b.fresh → a = b from
      by rintro ⟨_,_⟩ ⟨_,_⟩; simp; intros; simp_all) _ _ w f
  rw [money]
  exact ⟨a.1,b.1,a.2.1,b.2.1⟩

theorem ratio_iff (h : HistoryLaw v x r z) :
    Harm z r .relative ↔ r.money ∉ outcomes .ratio z.seats.live (r.money.old + r.money.fresh) := by
  obtain ⟨u,w,y⟩ := paid h
  have e : r.money.fresh = z.stock.diverted + z.actual.drawn.fresh := by
    simp only [Receipts.money,u,y]
  obtain ⟨a,b⟩ := h.actual.2.2
  have low : r.money.old ≤ z.seats.live.original := by omega
  have high : r.money.fresh ≤ z.seats.live.successor := by omega
  have cap := Nat.min_eq_left (Nat.add_le_add low high)
  simp [Harm,all_iff,Allowed,capacity,priority,low,high,cap]

theorem same_facts (a b : Rule) (same : a.voice = b.voice) (y : Answer)
    (ok : evaluate a x r = some y) :
    ∃ d e, evaluate b x r = some ⟨y.record,d,e⟩ := by
  have h := (evaluate_iff ..).mp ok |>.1
  rw [same] at h
  rw [evaluate,(audit_iff ..).mpr h]
  exact ⟨_,_,rfl⟩



theorem first_debit (h : HistoryLaw v x r z) :
    ⟨0,amount r.seized⟩ ∉ outcomes .originalFirst z.seats.live (amount r.seized) ↔
    0 < amount r.seized := by
  have k := h.actor.2.2.2.2.2.2.2.2.2.1
  rw [first_iff]
  simp only [first,Award.mk.injEq]
  omega

theorem split_exact (h : HistoryLaw v x r z) :
    z.part.predecessor = x.root.f.bond.creditor ∧
    z.part.acquired.creditor = x.root.f.person ∧
    z.part.acquired.units = x.root.f.paid ∧
    z.part.remaining + z.part.acquired.units = x.root.f.bond.units := by
  have tk := (Replacement.Benefit.authorized ..).mpr h.issued.1
  have iss := ((Replacement.Benefit.produced ..).mp tk).2
  obtain ⟨n,sol,_,_,_,pred,add,acq,_⟩ := (Replacement.issue_iff ..).mp iss
  have qty : n = x.root.f.paid := by
    obtain ⟨_,_,⟨_,a⟩|⟨_,_,⟨_,a⟩|⟨u,_⟩⟩⟩ := (Replacement.primary ..).mp sol
    · exact a
    · exact a
    · cases v <;> contradiction
  rw [acq,qty]
  exact ⟨pred,rfl,rfl,add⟩

def instruction (x : File) : CreditSafeguard.Order :=
  ⟨x.use.uid,x.use.deal,x.use.time,⟨x.use.what.actor,x.use.what.debt,x.use.what.asset⟩⟩




open CreditSafeguard in
theorem sale_link (h : HistoryLaw v x r z) (a m q)
    (lien : x.root.lien = some a) (market : x.source = .auction m)
    (act : x.use.what.act = .sellAt q) (top : q = best x.use.time m.bids)
    (same : z.seats.actor = z.part.acquired.creditor) :
    ∃ b, CreditSafeguard.evaluate (dossier v x.root a m) (some (instruction x)) = some b ∧
      b.portion = z.part ∧ b.actual.pool = z.stock.pool ∧ b.control.pool = z.stock.baseline ∧
      z.risk = min z.seats.live.original b.control.pool - min z.seats.live.original b.actual.pool := by
  have g := h.source
  simp only [Sources,lien,market,act] at g
  obtain ⟨tk,c,pos,⟨u,mem,ready,price⟩,n,bestN,eq⟩ := g
  have claim := (established _ _ _ tk).2.2.2.1
  obtain ⟨deal,_,actor,debt,_,asset,due,time,_⟩ := h.actor
  rw [market] at asset
  have sep : x.root.f.act.uid ≠ x.use.uid ∧ x.root.f.act.time.earlier x.use.time = true := by
    have t := h.time.1
    unfold marks at t
    cases t with
    | cons _ _ _ before =>
      have cut := before (stamp x.use) (Joint.append.mpr (.inr (List.mem_cons.mpr (.inl rfl))))
      exact ⟨cut.1,(Moment.before_iff ..).mpr cut.2⟩
  have tm : Timely (dossier v x.root a m) z.part (some (instruction x)) := by
    refine ⟨?_,sep.2,?_,?_,u,mem,ready,price.symm ▸ pos⟩
    · rintro _ h'
      cases h'
      exact ⟨Ne.symm sep.1,deal.trans tk.2.2.2.2.2.2.2.2.2.2.1.symm,
        actor.trans same,debt.trans claim.symm,asset⟩
    · rw [h.issued.2.2.2.1]
      exact due
    · exact c.symm ▸ time
  have former := (CreditSafeguard.evaluate_iff ..).mpr (calculate _ _ _ _ tk tm)
  refine ⟨_,former,rfl,?_,?_,?_⟩
  · rw [eq,top]; rfl
  · rw [eq,((top_iff ..).mp bestN).2]; rfl
  · have left := (no_double_draw _ _ _ _ _ (bounds h.actor h.source).2 h.actual).2.2.2.1
    have right := (no_double_draw _ _ _ _ _ (Nat.zero_le _) h.control).2.2.2.1
    rw [Record.risk,left,right,eq,top,((top_iff ..).mp bestN).2]
    rfl

end Dogma.ThirdLoss

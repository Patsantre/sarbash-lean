import Dogma.ExitInKind
import Dogma.CoverReturn
import Dogma.DamagesAsk





set_option autoImplicit false

namespace Dogma.ExitInKind
open Redress Redress.Release
open Redress.Release.Penalty.Series (Row received tape)
open Redress.Release.Worth.Ending (Review Finding)
open Obligations.Damages.PenaltyRecovery (Kind)
open Obligations.Penalty (DamagesRule)

structure Counter where
  price : Bond
  interlocked : Bool
  currency : Key
  record : Option (Item Review) := none

def pair (x : Matter) (p : Counter) : Exchange.Pair :=
  ⟨p.price,x.suit.obligation,p.interlocked⟩

def apart (x : Matter) (k : Key) :=
  x.charge.all fun c => k != c.award.fine.key

theorem apart_iff (x k) : apart x k=true ↔
    ∀ c, x.charge=some c → k≠c.award.fine.key := by
  cases h : x.charge <;> simp [apart,h,Option.all]

def linked (x : Matter) (p : Counter) :=
  Exchange.pair (pair x p) && p.price.object==.money p.currency && apart x p.price.key

def Mutual (x : Matter) (p : Counter) :=
  Exchange.Linked (pair x p) ∧ p.price.object=.money p.currency ∧
    ∀ c, x.charge=some c → p.price.key≠c.award.fine.key

theorem mutual_iff (x p) : linked x p=true ↔ Mutual x p := by
  simp [linked,Mutual,Exchange.pair_iff,apart_iff,and_assoc]

def prior (x : Matter) (d : Moment) :=
  (received x.rows).filter fun e => e.time.earlier d

def advance (x : Matter) (p : Counter) (r : Reason) :=
  match r with
  | some (.refusal,d) =>
    if linked x p then min p.price.units (volume p.price d (prior x d)) else 0
  | _ => 0

theorem advance_iff (x p r n) (pos : 0<n) :
    advance x p r=n ↔ ∃ d, r=some (.refusal,d) ∧ Mutual x p ∧
    ∃ a, Received p.price d (prior x d) a ∧ min p.price.units a=n := by
  have ne := Nat.ne_of_gt pos
  cases r with
  | none => simp [advance,Ne.symm ne]
  | some w =>
    obtain ⟨k,d⟩ := w
    cases k <;> simp [advance,← received_iff,Ne.symm ne,← mutual_iff]
    split <;> simp_all [Ne.symm ne]

def receipts (x : Matter) (p : Counter) (d : Moment) :=
  (prior x d).filter p.price.direct



def later (x : Matter) (d : Moment) :=
  (received x.rows).filter fun e => d.earlier e.time

def identified (x : Matter) (p : Counter) (d t : Moment)
    (y : Item Delivery) (a : Item Review) :=
  p.price.direct y && decide (y.what.units≤p.price.units) &&
  y.uid != x.suit.obligation.key && y.uid != p.price.key && apart x y.uid &&
  a.deal==y.deal && a.what.receipt==y.uid &&
  a.what.who==y.what.recipient && a.what.fromWhom==y.what.giver &&
  decide (a.what.held≤y.what.units) &&
  (x.letter.any fun l => l.note.uid==a.what.event && a.uid != l.note.uid) &&
  d.earlier a.time && ((tape x.rows t).all fun e => a.uid != e.uid && a.time != e.time)
  && (received (tape x.rows t)).all fun e =>
    decide (e.deal=y.deal → e.what.forKey=y.uid → d.earlier e.time=true)

def Identified (x : Matter) (p : Counter) (d t : Moment)
    (y : Item Delivery) (a : Item Review) :=
  Qualifies p.price y ∧ y.what.units≤p.price.units ∧
  y.uid≠x.suit.obligation.key ∧ y.uid≠p.price.key ∧
  (∀ c, x.charge=some c → y.uid≠c.award.fine.key) ∧
  a.deal=y.deal ∧ a.what.receipt=y.uid ∧
  a.what.who=y.what.recipient ∧ a.what.fromWhom=y.what.giver ∧
  a.what.held≤y.what.units ∧
  (∃ l, x.letter=some l ∧ l.note.uid=a.what.event ∧ a.uid≠l.note.uid) ∧
  d.earlier a.time=true ∧ (∀ e∈tape x.rows t, a.uid≠e.uid ∧ a.time≠e.time) ∧
  ∀ e∈received (tape x.rows t), e.deal≠y.deal ∨ e.what.forKey≠y.uid ∨ d.earlier e.time=true

theorem identified_iff (x p d t y a) :
    identified x p d t y a=true ↔ Identified x p d t y a := by
  cases h : x.letter <;>
    simp [identified,Identified,h,Option.any,direct_iff,apart_iff,List.all_eq_true,and_assoc]

def transfer (p : Counter) (y : Item Delivery) (a : Item Review) : Item Gain.Transfer :=
  ⟨y.uid,y.deal,y.time,y.what.giver,y.what.recipient,p.currency,
    y.what.units,a.what.held,a.what.atExpense⟩

def review (x : Matter) (p : Counter) (d t : Moment) (y : Item Delivery) :=
  match p.record with
  | none => Finding.unverified
  | some a =>
    if !a.time.through t then .unverified else
    if !identified x p d t y a then .conflicting else
    match Gain.recover (transfer p y a) with
    | none => .notShown
    | some b => .due b (balance b t (later x d))

def refund (x : Matter) (p : Counter) (t : Moment) (r : Reason) :=
  match r with
  | some (.refusal,d) =>
    if linked x p then
      match receipts x p d with
      | [] => Finding.notShown
      | [y] => review x p d t y
      | _ => .outside
    else .outside
  | some (.simultaneous,_) => .unverified
  | _ => .noNotice

def Title (x : Matter) (p : Counter) (d t : Moment) (b : Bond) :=
  Mutual x p ∧ ∃ y a, receipts x p d=[y] ∧ p.record=some a ∧
    a.time.through t=true ∧ Identified x p d t y a ∧ Gain.Unjust (transfer p y a) b

theorem review_iff (x p d t y b m) :
    review x p d t y=.due b m ↔
      (∃ a, p.record=some a ∧ a.time.through t=true ∧ Identified x p d t y a ∧
       Gain.Unjust (transfer p y a) b) ∧ balance b t (later x d)=m := by
  simp only [review,← identified_iff,← Gain.recover_iff]
  cases h : p.record with
  | none => simp
  | some a =>
    cases k : a.time.through t <;> cases j : identified x p d t y a <;>
      simp [k,j,h]
    cases g : Gain.recover (transfer p y a) <;> simp [g]
    intro eq; rw [eq]

theorem refund_iff (x p t r b m) :
    refund x p t r=.due b m ↔
      ∃ d, r=some (.refusal,d) ∧ Title x p d t b ∧
        ∃ n, Received b t (later x d) n ∧ Balances b.units n m := by
  cases r with
  | none => simp [refund]
  | some w =>
    obtain ⟨k,d⟩ := w
    cases k <;> simp [refund,Title,← balance_iff,← mutual_iff]
    cases linked x p with
    | false => simp
    | true =>
      cases g : receipts x p d with
      | nil => simp
      | cons y ys =>
        cases ys <;> simp [review_iff,and_assoc]

private theorem filter_volume (b : Bond) (t : Moment) (xs : List (Item Delivery)) :
    volume b t (xs.filter b.direct) = volume b t xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases h : b.direct e <;> simp [volume,List.filter_cons,h,ih]

theorem oneAdvance (x p d y) (ok : receipts x p d=[y]) (m : Mutual x p)
    (bound : y.what.units≤p.price.units) :
    advance x p (some (.refusal,d))=y.what.units := by
  have mem : y∈receipts x p d := by simp [ok]
  obtain ⟨v,k⟩ := List.mem_filter.mp mem
  have before := (List.mem_filter.mp v).2
  have time : y.time.through d=true := by simp [Moment.through,before]
  have g : (prior x d).filter p.price.direct=[y] := ok
  simp only [advance,(mutual_iff ..).mpr m,if_true,← filter_volume p.price d (prior x d),g]
  simp [volume,k,time,Nat.min_eq_right bound]



theorem returnAccount (x p t r b m) (due : refund x p t r=.due b m) :
    b.deal=x.suit.obligation.deal ∧ b.debtor=x.suit.obligation.debtor ∧
    b.creditor=x.suit.obligation.creditor ∧ b.basis=.enrichment ∧
    b.object=.money p.currency ∧ b.key≠x.suit.obligation.key ∧
    b.key≠p.price.key ∧ (∀ c, x.charge=some c → b.key≠c.award.fine.key) ∧
    0<b.units ∧ ∃ a, p.record=some a ∧ b.key=a.what.receipt ∧
      a.what.held + b.units=advance x p r ∧
      m.credited + m.openAmount=b.units ∧ (m.openAmount=0 ∨ m.extra=0) := by
  obtain ⟨d,rfl,⟨link,y,a,one,record,_,id,unjust⟩,_,_,bal⟩ := (refund_iff ..).mp due
  obtain ⟨paid,bound,main,price,other,_,rec,_⟩ := id
  obtain ⟨deal,_,⟨payer,payee,_⟩,_⟩ := paid
  obtain ⟨_,_,n,pos,size,rfl⟩ := unjust
  obtain ⟨_,same,_,buyer,seller,_⟩ := link.1
  exact ⟨deal.trans same,payee.symm.trans seller,payer.symm.trans buyer,
    rfl,rfl,main,price,other,pos,a,record,rec.symm,
    size.trans (oneAdvance _ _ _ _ one link bound).symm,bal.1,bal.2.2⟩




def exclusive (b : Bond) (src : Option Injury.Selection.Source) :=
  Evidence.conclude (Injury.Selection.types b src) fun k => decide (k=Kind.exclusive)

theorem exclusive_iff (b src) : (exclusive b src).allows true=true ↔
    ∃ u, src=some u ∧ u.deal=b.deal ∧ u.affected=b.key ∧
      u.applies.allows true=true ∧ u.form=.exclusive := by
  simp only [exclusive,Evidence.conclude_iff,decide_eq_true_eq,exists_eq_right]
  cases src with
  | none => simp [Injury.Selection.types]
  | some a =>
    simpa using Injury.Selection.effective b a .exclusive (by decide)

theorem exclusive_effect (p : Nat) (d : Option Nat) :
    Injury.Selection.permits .exclusive .penalty=true ∧
    Injury.Selection.permits .exclusive .damages=false ∧
    Injury.Selection.provisional .exclusive p d=(p,some 0) := by
  exact ⟨rfl,rfl,rfl⟩

structure Report where
  original : Decision
  ceiling : Nat
  restitution : Finding
  exclusiveTerm : Evidence
  deriving DecidableEq, Repr




def run (x : Matter) (p : Counter) (t : Moment) (src : Option Injury.Selection.Source := none) :=
  (evaluate x t).map fun z =>
    Report.mk z (advance x p z.cause) (refund x p t z.cause) (exclusive x.suit.obligation src)

theorem run_iff (x p t src z) : run x p t src=some z ↔
    Valid x t ∧ First x t z.original.cause ∧
    ask x t z.original.cause .no=z.original.inKind ∧
    advance x p z.original.cause=z.ceiling ∧ refund x p t z.original.cause=z.restitution ∧
    exclusive x.suit.obligation src=z.exclusiveTerm := by
  unfold run
  cases k : evaluate x t with
  | none =>
    simp
    rintro a b c
    have pos := (outcome_iff x t .no z.original).mpr ⟨a,b,c⟩
    rw [k] at pos
    contradiction
  | some w =>
    have q : w=z.original ↔ Valid x t ∧ First x t z.original.cause ∧
        ask x t z.original.cause .no=z.original.inKind := by
      rw [← outcome_iff,k,Option.some.injEq]
    cases z
    simp at q
    simp [← and_assoc,← q]
    intro _; simp [and_assoc]
    intro e; rw [e]

theorem barred (x t k d) (a : First x t (some (k,d))) (m : Evidence) :
    ask x t (some (k,d)) m=(if m=.conflict then .conflict else .no) := by
  have cut := byCut _ _ _ _ a
  have g : t.earlier d=false := by
    rw [← Bool.not_eq_true,Moment.before_iff]
    rw [Moment.through_iff] at cut
    omega
  have al : Nature.alive (residual x.suit (some (k,d))) t=false := by
    simp [Nature.alive,residual,Option.all,g]
  unfold ask
  dsimp only
  cases m <;> simp [after,al,Evidence.conclude,Evidence.options,Evidence.allows]

theorem withReturn_iff (x p t src d b m) :
    (∃ z, run x p t src=some z ∧ z.original=⟨some (.refusal,d),.no⟩ ∧
      z.restitution=.due b m) ↔
    Valid x t ∧ ByNotice x t d ∧ (∀ v, ByFee x t v → d.earlier v=true) ∧
    Title x p d t b ∧ ∃ n, Received b t (later x d) n ∧ Balances b.units n m := by
  constructor
  · rintro ⟨z,g,o,r⟩
    obtain ⟨v,a,_,_,j,_⟩ := (run_iff ..).mp g
    rw [o] at a j
    rw [r] at j
    obtain ⟨e,eq,q,c⟩ := (refund_iff ..).mp j
    have h : d=e := (Prod.mk.inj (Option.some.inj eq)).2
    subst e
    exact ⟨v,a.1,a.2,q,c⟩
  · rintro ⟨v,g,w,q,c⟩
    have a : First x t (some (.refusal,d)) := ⟨g,w⟩
    exact ⟨⟨⟨some (.refusal,d),.no⟩,_,.due b m,_⟩,(run_iff ..).mpr
      ⟨v,a,barred _ _ _ _ a .no,rfl,(refund_iff ..).mpr ⟨d,rfl,q,c⟩,rfl⟩,rfl,rfl⟩

theorem automaticFee_iff (x t d) :
    evaluate x t=some ⟨some (.fee,d),.no⟩ ↔
    Valid x t ∧ ByFee x t d ∧ ∀ u, ByNotice x t u → d.earlier u=true := by
  rw [outcome_iff]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,barred x t .fee d h.2 .no⟩⟩



theorem partialAnalogy (x p t src src' z) (g : run x p t src=some z) :
    run x p t src'=some {z with exclusiveTerm:=exclusive x.suit.obligation src'} := by
  obtain ⟨v,f,a,q,r,_⟩ := (run_iff ..).mp g
  exact (run_iff ..).mpr ⟨v,f,a,q,r,rfl⟩



theorem contract_iff (s xs l t) (absent : l.lostByDelay=false) :
    evaluate ⟨s,xs,some l,none⟩ t=some ⟨some (.refusal,l.note.time),.no⟩ ↔
      Trace.Admissible (tape xs t) ∧
      (∀ e∈tape xs t, e.uid≠l.note.uid) ∧ Addressed s l ∧
      l.note.time.through t=true ∧ Nature.alive s l.note.time=true ∧
      (∃ n, Received s.obligation l.note.time (received xs) n ∧ n<s.obligation.units) ∧ Agreed l := by
  let x : Matter := ⟨s,xs,some l,none⟩
  have no (v) : ¬ ByFee x t v := by simp [ByFee,x]
  have h : evaluate x t=some ⟨some (.refusal,l.note.time),.no⟩ ↔
      Valid x t ∧ ByNotice x t l.note.time := by
    rw [outcome_iff]
    constructor
    · exact fun a => ⟨a.1,a.2.1.1⟩
    · rintro ⟨v,w⟩
      have a : First x t (some (.refusal,l.note.time)) :=
        ⟨w,fun u q => (no u q).elim⟩
      exact ⟨v,a,barred _ _ _ _ a .no⟩
  rw [h]
  simp [x,Valid,ByNotice,Lawful,absent,Nature.alive_iff,and_assoc]
  constructor
  · rintro ⟨g,z,a,b,r⟩
    exact ⟨z,g b,a,b,r⟩
  · rintro ⟨z,g,a,b,r⟩
    exact ⟨fun _ => g,z,a,b,r⟩

def penaltyBond (x : Matter) (c : Charge) : Bond :=
  let b := x.suit.obligation
  ⟨c.award.fine.key,b.deal,b.key,.derived b.key,b.debtor,b.creditor,
    .doAct,.money c.award.currency,c.award.fine.units⟩




def lossLimits (x : Matter) (t : Moment) (event : Injury.Selection.Event)
    (src : Option Injury.Selection.Source) (loss : Option Nat) :=
  match x.charge with
  | none => []
  | some c =>
    if event.obligation==x.suit.obligation && event.suitable && (check x t).isSome &&
        c.award.fine.key != x.suit.obligation.key && c.award.fine==penaltyBond x c then
      (Injury.Selection.allowed .request event t t [] src).map fun r =>
        (r,Injury.Selection.provisional r c.award.fine.units loss)
    else []

theorem lossLimits_iff (x t event src loss r z) :
    (r,z) ∈ lossLimits x t event src loss ↔
      ∃ c, x.charge=some c ∧ event.obligation=x.suit.obligation ∧ event.suitable=true ∧
        Valid x t ∧ c.award.fine.key≠x.suit.obligation.key ∧
        c.award.fine=penaltyBond x c ∧ event.stamp.through t=true ∧
        (∃ k∈Injury.Selection.types x.suit.obligation src,
          r∈Injury.Selection.pick .request event t t [] k) ∧
        Injury.Selection.provisional r c.award.fine.units loss=z := by
  have v : (check x t).isSome=true ↔ Valid x t := by
    rw [← valid_iff]; cases check x t <;> simp
  have cut : t.through t=true := by simp [Moment.through]
  cases h : x.charge with
  | none => simp [lossLimits,h]
  | some c =>
    by_cases e : event.obligation=x.suit.obligation
    · simp [lossLimits,h,e,v,List.mem_map,Injury.Selection.right,Trace.Admissible.nil,cut,
        and_assoc]
      split
      · rename_i val
        simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,e,true_and,v,and_assoc] at val
        obtain ⟨ok,proved,key,matchFine⟩ := val
        rw [and_iff_right ok,and_iff_right proved,and_iff_right key,and_iff_right matchFine]
        simp [Injury.Selection.right,Trace.Admissible.nil,e,cut,and_assoc]
        intro _; constructor
        · rintro ⟨_,q,rfl,eq⟩; exact ⟨q,eq⟩
        · rintro ⟨q,eq⟩; exact ⟨_,q,rfl,eq⟩
      · rename_i bad
        simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,e,true_and,v,and_assoc] at bad
        simp only [List.not_mem_nil,false_iff]
        exact fun h => bad ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩
    simp [lossLimits,h,e]

theorem exclusiveScope_iff (x p t src z) (event : Injury.Selection.Event) (c : Charge) (loss : Option Nat)
    (ok : run x p t src=some z) (charge : x.charge=some c)
    (debt : event.obligation=x.suit.obligation) (kind : event.suitable=true)
    (key : c.award.fine.key≠x.suit.obligation.key) (same : c.award.fine=penaltyBond x c)
    (date : event.stamp.through t=true) :
    (.exclusive,c.award.fine.units,some 0) ∈ lossLimits x t event src loss ↔
    z.exclusiveTerm.allows true=true := by
  obtain ⟨v,_,_,_,_,e⟩ := (run_iff ..).mp ok
  rw [← e,exclusive,Evidence.conclude_iff,lossLimits_iff]
  constructor
  · rintro ⟨c',_,_,_,_,_,_,_,⟨k,g,h⟩,_⟩
    refine ⟨k,g,?_⟩
    cases k <;> simp [Injury.Selection.pick,Injury.Selection.first,
      Injury.Selection.alternatives] at h ⊢
  · rintro ⟨k,g,d⟩
    have eq : k=.exclusive := of_decide_eq_true d
    subst k
    exact ⟨c,charge,debt,kind,v,key,same,date,⟨_,g,.head _⟩,rfl⟩

end Dogma.ExitInKind

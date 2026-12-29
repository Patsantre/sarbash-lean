import Dogma.LotAcquired



set_option autoImplicit false
namespace Dogma.LotAcquired
open SecurityInKind SecuritiesPerformance

structure Further where
  decision : Item Accepted.Decision
  accepted : Nat
  attributed : Nat
  known : Option Moment

structure Batch where
  lot : Lot
  later : List Further := []



def follow (x : Act) (e : Further) : Act :=
  {x with
    move := {x.move with date := e.decision.time},
    raw := {x.raw with attributed := e.attributed},
    stage := .accepted e.decision e.accepted, known := e.known}

def Batch.parts (a : Batch) := a.lot.act :: a.later.map (follow a.lot.act)

def accepted : List Act → Nat
  | [] => 0
  | x::xs => taken x + accepted xs

def checkBatch (f : Case) (a : Batch) :=
  title f f.original a.lot.act && transfer f f.original a.lot &&
  a.lot.record.what.units == a.lot.act.raw.delivery.what.units &&
  decide (accepted a.parts ≤ a.lot.record.what.units)

def Backed (f : Case) (a : Batch) :=
  Title f f.original a.lot.act ∧ Transfer f f.original a.lot ∧
  a.lot.record.what.units = a.lot.act.raw.delivery.what.units ∧
  accepted a.parts ≤ a.lot.record.what.units

theorem checkBatch_iff (f a) : checkBatch f a = true ↔ Backed f a := by
  simp [checkBatch,Backed,title_iff,transfer_iff,and_assoc]


theorem noBorrow (f a) (h : a.lot.record.what.units < accepted a.parts) :
    checkBatch f a = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => Nat.not_le_of_lt h ((checkBatch_iff ..).mp ok).2.2.2

def stamp (x : Act) : Item Nat :=
  let uid := match x.stage with
    | .accepted d _ => d.uid
    | _ => x.raw.delivery.uid
  ⟨uid,x.move.deal,x.move.date,taken x⟩

structure Journal where
  file : Case
  scale : Scale
  cut : Moment
  batches : List Batch
  reserved : List Key := []

def Journal.lots (j : Journal) := j.batches.map Batch.lot
def Journal.acts (j : Journal) := j.batches.bind Batch.parts
def Journal.keys (j : Journal) :=
  j.scale.uid :: (j.file.numbers j.lots ++
    j.batches.bind (fun a => a.later.map (fun e => e.decision.uid)))




def screen (j : Journal) :=
  Sequence.order j.file j.cut j.lots && j.batches.all (checkBatch j.file) &&
  Trace.ordered (j.acts.map stamp) && Many.distinct j.keys &&
  j.keys.all (fun k => decide (k ∉ j.reserved)) &&
  j.file.prior.all (fun e => j.acts.all (fun x => e.time != x.move.date)) &&
  decide (registered j.lots ≤ j.file.stock.available)

def Admissible (j : Journal) :=
  Sequence.Order j.file j.cut j.lots ∧ (∀ a ∈ j.batches, Backed j.file a) ∧
  Trace.Admissible (j.acts.map stamp) ∧ Many.Distinct j.keys ∧
  (∀ k ∈ j.keys, k ∉ j.reserved) ∧
  (∀ e ∈ j.file.prior, ∀ x ∈ j.acts, e.time ≠ x.move.date) ∧
  registered j.lots ≤ j.file.stock.available

theorem screen_iff (j) : screen j = true ↔ Admissible j := by
  simp only [screen,Admissible,Bool.and_eq_true,Sequence.order_iff,List.all_eq_true,
    checkBatch_iff,Trace.ordered_iff,Many.distinct_iff,bne_iff_ne,decide_eq_true_eq,and_assoc]

def priorTo (f : Case) (x : Act) := f.prior.filter (fun e => e.time.earlier x.move.date)

def ledger (f : Case) (s : Scale) (t : Moment) (used : Nat) : List Act → Option Book
  | [] =>
    if Sequence.total f t + used ≤ f.original.b.units ∧ used ≤ f.cover.cap ∧
        used * s.what.price ≤ s.what.ceiling then
      some ⟨initial f (Sequence.total f t + used),f.cover.cap - used,[]⟩
    else none
  | x::xs => do
    let n := volume f.original.b t (priorTo f x)
    let z ← part f s t (initial f (n + used)) used x
    let b ← ledger f s t (used + z.share.acquired.b.units) xs
    return put z b

inductive Flow (f : Case) (s : Scale) (t : Moment) : Nat → List Act → Book → Prop
  | endDay {paid used free} (history : Received f.original.b t f.prior paid)
      (debt : paid + used ≤ f.original.b.units) (room : used + free = f.cover.cap)
      (money : used * s.what.price ≤ s.what.ceiling) :
      Flow f s t used [] ⟨initial f (paid + used),free,[]⟩
  | next {paid used x z xs b} (history : Received f.original.b t (priorTo f x) paid)
      (award : Passes f s t (initial f (paid + used)) used x z)
      (rest : Flow f s t (used + x.raw.attributed) xs b) :
      Flow f s t used (x::xs) (put z b)

theorem ledger_iff (f s t used xs b) :
    ledger f s t used xs = some b ↔ Flow f s t used xs b := by
  constructor
  · induction xs generalizing used b with
    | nil =>
      rw [ledger]
      split
      · next h =>
        intro e
        cases Option.some.inj e
        exact .endDay ((Sequence.recordTotal ..).mp rfl) h.1 (by omega) h.2.2
      · intro h; cases h
    | cons x xs ih =>
      rw [ledger]
      intro h
      obtain ⟨z,g,k⟩ := Option.bind_eq_some.mp h
      obtain ⟨last,tail,e⟩ := Option.bind_eq_some.mp k
      have pass := (part_iff ..).mp g
      rw [(extent pass).2.1] at tail
      cases Option.some.inj e
      exact .next ((Dogma.received_iff ..).mp rfl) pass (ih _ _ tail)
  · intro h
    induction h with
    | endDay history debt room money =>
      rw [ledger,(Sequence.recordTotal ..).mpr history,if_pos ⟨debt,by omega,money⟩]
      congr 2
      omega
    | next history award _ ih =>
      simp only [ledger,(Dogma.received_iff ..).mpr history,(part_iff ..).mpr award,
        bind,Option.bind,(extent award).2.1,ih,Option.pure_def]

theorem sums {f s t used xs b} (h : Flow f s t used xs b) :
    Sequence.total f t + used + amount xs + b.balance.b.units = f.original.b.units ∧
    used + amount xs + b.room = f.cover.cap ∧
    (used + amount xs) * s.what.price ≤ s.what.ceiling ∧
    acquired b.awards = amount xs ∧ amount xs ≤ accepted xs ∧
    b.awards.length = xs.length ∧
    b.balance = initial f (Sequence.total f t + used + amount xs) := by
  induction h with
  | endDay history debt room money =>
    rw [(Sequence.recordTotal ..).mpr history]
    simp only [amount,accepted,acquired,initial,Nat.add_zero]
    exact ⟨by omega,room,money,trivial,Nat.le_refl _,rfl,trivial⟩
  | @next paid used x z xs b _ a _ ih =>
    obtain ⟨debt,lim,cash,got,le,len,bal⟩ := ih
    obtain ⟨_,qty,takenLe,_⟩ := extent a
    simp only [put,acquired,amount,accepted,qty,List.length_cons,got,len]
    simp only [Nat.add_assoc] at debt lim cash bal ⊢
    exact ⟨debt,lim,cash,trivial,Nat.add_le_add takenLe le,trivial,bal⟩

theorem batchBound {f : Case} (as : List Batch) (h : ∀ a ∈ as, Backed f a) :
    accepted (as.bind Batch.parts) ≤ registered (as.map Batch.lot) := by
  have append (xs ys : List Act) : accepted (xs ++ ys) = accepted xs + accepted ys := by
    induction xs with
    | nil => simp [accepted]
    | cons x xs ih =>
      change taken x + accepted (xs ++ ys) = taken x + accepted xs + accepted ys
      rw [ih,Nat.add_assoc]
  induction as with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    change accepted (a.parts ++ as.bind Batch.parts) ≤
      a.lot.record.what.units + registered (as.map Batch.lot)
    rw [append]
    exact Nat.add_le_add (h a (.head _)).2.2.2 (ih (fun y m => h y (.tail _ m)))

structure Report where
  book : Book
  stockLeft : Nat
  pending : Nat
  unapplied : Nat
  currency : Key
  equivalent : Nat
  freeMoney : Nat
  deriving Repr, DecidableEq

def report (j : Journal) (b : Book) : Report :=
  let qty := acquired b.awards
  let cash := qty * j.scale.what.price
  ⟨b,j.file.stock.available - registered j.lots,registered j.lots - accepted j.acts,
    accepted j.acts - qty,j.scale.what.currency,cash,j.scale.what.ceiling - cash⟩

def evaluate (j : Journal) :=
  if screen j then (ledger j.file j.scale j.cut 0 j.acts).map (report j) else none

def Account (j : Journal) (v : Report) :=
  Admissible j ∧ Flow j.file j.scale j.cut 0 j.acts v.book ∧
  registered j.lots + v.stockLeft = j.file.stock.available ∧
  accepted j.acts + v.pending = registered j.lots ∧
  amount j.acts + v.unapplied = accepted j.acts ∧
  v.currency = j.scale.what.currency ∧ v.equivalent = amount j.acts * j.scale.what.price ∧
  v.equivalent + v.freeMoney = j.scale.what.ceiling

theorem evaluate_iff (j v) : evaluate j = some v ↔ Account j v := by
  unfold evaluate
  split
  · next ok =>
    have ready := (screen_iff j).mp ok
    have supply := ready.2.2.2.2.2.2
    have bound : accepted j.acts ≤ registered j.lots := batchBound _ ready.2.1
    constructor
    · intro h
      obtain ⟨b,k,rfl⟩ := Option.map_eq_some.mp h
      have flow := (ledger_iff ..).mp k
      obtain ⟨_,_,cost,g,le,_⟩ := sums flow
      rw [Nat.zero_add] at cost
      refine ⟨ready,flow,?_,?_,?_,rfl,?_,?_⟩ <;> simp only [report,g] <;> omega
    · cases v with
      | mk b stock pending extra cur cash free =>
        rintro ⟨_,flow,inv,wait,spare,rfl,eq,room⟩
        rw [(ledger_iff ..).mpr flow]
        have g := (sums flow).2.2.2.1
        simp only [Option.map,report,g,Option.some.injEq,Report.mk.injEq]
        dsimp only at inv wait spare eq room
        exact ⟨trivial,by omega,by omega,by omega,trivial,by omega,by omega⟩
  · next bad =>
    exact iff_of_false (by simp) (fun v => bad ((screen_iff ..).mpr v.1))

theorem refused_iff (j) : evaluate j = none ↔ ¬ ∃ v, Account j v := by
  simp only [←evaluate_iff]
  cases evaluate j <;> simp

theorem balance {j v} (h : evaluate j = some v) :
    Sequence.total j.file j.cut + acquired v.book.awards + v.book.balance.b.units =
      j.file.original.b.units ∧
    acquired v.book.awards + v.book.room = j.file.cover.cap ∧
    acquired v.book.awards + v.unapplied + v.pending + v.stockLeft = j.file.stock.available ∧
    acquired v.book.awards * j.scale.what.price + v.freeMoney = j.scale.what.ceiling ∧
    v.book.awards.length = j.acts.length := by
  obtain ⟨_,flow,stock,pending,extra,_,eq,money⟩ := (evaluate_iff ..).mp h
  obtain ⟨tot,lim,_,got,_,len,_⟩ := sums flow
  rw [got,←eq]
  exact ⟨by omega,by omega,by omega,money,len⟩



theorem item {f s t used xs b} (h : Flow f s t used xs b) (z : Award) (m : z ∈ b.awards) :
    ∃ x ∈ xs, ∃ paid k, used ≤ k ∧ Received f.original.b t (priorTo f x) paid ∧
      Passes f s t (initial f (paid + k)) k x z ∧
      paid + k + z.share.acquired.b.units + z.share.prior.b.units = f.original.b.units := by
  induction h with
  | endDay => contradiction
  | @next n used x a xs b prior first _ ih =>
    rcases List.mem_cons.mp m with rfl|later
    · obtain ⟨pos,qty,_,_,_,bal,_⟩ := extent first
      have q : (initial f (n + used)).b.units = f.original.b.units - (n + used) := rfl
      exact ⟨x,.head _,n,used,Nat.le_refl _,prior,first,by omega⟩
    · obtain ⟨y,mem,n,k,lo,rest⟩ := ih later
      exact ⟨y,.tail _ mem,n,k,by omega,rest⟩

theorem eachPart {j v} (h : evaluate j = some v) (z : Award) (m : z ∈ v.book.awards) :
    ∃ x ∈ j.acts, ∃ paid k, Received j.file.original.b j.cut (priorTo j.file x) paid ∧
      Passes j.file j.scale j.cut (initial j.file (paid + k)) k x z ∧
      z.share.acquired.b.creditor = j.file.grant.what.provider ∧
      z.share.acquired.b.debtor = j.file.original.b.debtor ∧
      z.share.acquired.b.key = j.file.original.b.key ∧
      z.share.acquired.terms = j.file.original.terms ∧ z.share.atDate = x.move.date ∧
      z.share.acquired.b.units ≤ j.scale.what.perPart ∧
      (k + z.share.acquired.b.units) * j.scale.what.price ≤ j.scale.what.ceiling ∧
      paid + k + z.share.acquired.b.units + z.share.prior.b.units = j.file.original.b.units := by
  obtain ⟨x,mem,n,k,_,prior,a,q⟩ := item ((evaluate_iff ..).mp h).2.1 z m
  obtain ⟨_,qty,le,_,one,_,_,money,_⟩ := extent a
  refine ⟨x,mem,n,k,prior,a,(partiesAndDate a).2.1,?_,?_,?_,a.2.2.1.2.2.2,
    by omega,by rw [qty]; exact money,q⟩ <;> rw [a.2.2.1.2.1] <;> rfl



def together (j : Journal) (others : List Request) := do
  let v ← evaluate j
  let bs ← Sequence.result ⟨j.cut,others,j.reserved ++ j.keys⟩
  if apart j.reserved (.securities j.file j.lots) others then some (v,bs) else none

theorem together_iff (j others v bs) :
    together j others = some (v,bs) ↔ Account j v ∧
      Sequence.Joint j.cut (j.reserved ++ j.keys) others bs ∧
      Apart j.reserved (.securities j.file j.lots) others := by
  unfold together
  simp only [bind, Option.bind_eq_some, evaluate_iff, Sequence.result_iff]
  split <;> simp_all [apart_iff]

theorem noSecondStock (j : Journal) (others : List Request)
    (same : (j.file.stock.debit.account,j.file.stock.issue) ∈ others.bind Request.funds) :
    together j others = none := by
  cases h : together j others with
  | none => rfl
  | some pair =>
    obtain ⟨v,bs⟩ := pair
    exact False.elim (((together_iff ..).mp h).2.2.2 _ (.head _) same)



theorem sameOrder {j v} (h : evaluate j = some v) :
    v.book.awards.map (fun z => (z.share.acquired.b.creditor,z.share.acquired.b.units,z.share.atDate)) =
    j.acts.map (fun x => (x.raw.delivery.what.giver,x.raw.attributed,x.move.date)) := by
  have aux {f s t used xs b} (a : Flow f s t used xs b) :
      b.awards.map (fun z => (z.share.acquired.b.creditor,z.share.acquired.b.units,z.share.atDate)) =
      xs.map (fun x => (x.raw.delivery.what.giver,x.raw.attributed,x.move.date)) := by
    induction a with
    | endDay => rfl
    | next _ step _ ih =>
      simp only [put,List.map_cons,(partiesAndDate step).1,step.2.2.1.2.2.2,ih]
  exact aux ((evaluate_iff ..).mp h).2.1



theorem receipt {j v} (h : evaluate j = some v) (z : Award) (m : z ∈ v.book.awards) :
    ∃ a ∈ j.batches, ∃ x ∈ a.parts, ∃ d,
      Backed j.file a ∧ x.raw.delivery = a.lot.act.raw.delivery ∧
      x.stage = .accepted d (taken x) ∧ d.what.byWhom = j.file.original.b.creditor ∧
      d.what.forEvent = a.lot.record.what.forEvent ∧ d.what.debt = j.file.original.b.key ∧
      a.lot.record.time.through d.time = true ∧ z.share.atDate = d.time ∧
      z.share.acquired.b.units ≤ taken x ∧ taken x ≤ a.lot.record.what.units := by
  obtain ⟨x,mem,n,k,_,step,_⟩ := eachPart h z m
  have locate (as : List Batch) (hm : x ∈ as.bind Batch.parts) : ∃ a ∈ as, x ∈ a.parts := by
    induction as with
    | nil => contradiction
    | cons a as ih =>
      change x ∈ a.parts ++ as.bind Batch.parts at hm
      rcases Joint.append.mp hm with here | later
      · exact ⟨a,.head _,here⟩
      · obtain ⟨y,hy,mx⟩ := ih later
        exact ⟨y,.tail _ hy,mx⟩
  obtain ⟨a,inList,hx⟩ := locate j.batches mem
  have back := ((evaluate_iff ..).mp h).1.2.1 a inList
  have identity : x.raw.delivery = a.lot.act.raw.delivery := by
    rcases List.mem_cons.mp hx with e|g
    · rw [e]
    · obtain ⟨y,_,rfl⟩ := List.mem_map.mp g
      rfl
  obtain ⟨_,_,_,_,_,_,d,_,st,who,debt,id,_,tm,date,_⟩ := partiesAndDate step
  obtain ⟨_,qty,le,hi,_⟩ := extent step
  rw [identity] at id tm hi
  exact ⟨a,inList,x,hx,d,back,identity,st,who,id.trans back.2.1.1.symm,debt,
    by rw [back.2.1.2.2.1]; exact tm,date,qty.symm ▸ le,by rw [back.2.2.1]; exact hi⟩

end Dogma.LotAcquired

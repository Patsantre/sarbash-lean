import Dogma.BankStandstillNotice




set_option autoImplicit false
namespace Dogma.Guarantee.Pause.Standstill
open Inaction (Loss observed concerned)

inductive Phase where | during | later deriving DecidableEq, Repr

def phase (x : Input) (e : Item Loss) :=
  if e.time.earlier (cutoff .actual x.span) then Phase.during else Phase.later

theorem later_iff (x e) : phase x e = .later ↔
    (cutoff .actual x.span).through e.time = true := by
  unfold phase
  split <;> simp [Moment.through_iff,Moment.before_iff] at * <;> omega



def regularEnd (x : Input) := x.span.release.all (·.through (resume x.span))

def verified (x : Input) (e : Item Loss) :=
  Inaction.names x.file x.act x.cut e &&
  e.deal == x.act.doc && e.what.pause == x.act.id && e.what.asset == x.file.copy.sent.text.object &&
  e.uid != x.act.id && e.uid != x.act.claim && e.time.through x.cut &&
  x.file.start.through e.time && Maturity.live x.file e.time &&
  (Maturity.close x.file e.time).any (fun z => decide (0 < z.onDemand)) &&
  decide (e.what.credit ≤ e.what.full) && (phase x e == Phase.during || regularEnd x)

theorem verified_iff (x e) : verified x e = true ↔
    Inaction.names x.file x.act x.cut e = true ∧ e.deal = x.act.doc ∧
    e.what.pause = x.act.id ∧ e.what.asset = x.file.copy.sent.text.object ∧
    e.uid ≠ x.act.id ∧ e.uid ≠ x.act.claim ∧ e.time.through x.cut = true ∧
    x.file.start.through e.time = true ∧ Maturity.live x.file e.time = true ∧
    (∃ z, Maturity.close x.file e.time = some z ∧ 0 < z.onDemand) ∧
    e.what.credit ≤ e.what.full ∧ (phase x e = .during ∨ regularEnd x = true) := by
  cases k : Maturity.close x.file e.time <;> simp [verified,k,Option.any,and_assoc]

theorem during_iff (x e) : concerned x.file x.act x.cut e = true ↔
    verified x e = true ∧ phase x e = .during := by
  have k : running x.span e.time = true ↔
      x.file.start.through e.time = true ∧ phase x e = .during := by
    rw [active_iff]
    cases a : e.time.earlier (cutoff .actual x.span) <;> simp [phase,a] <;> rfl
  change running (Docket.suspension (Maturity.docket x.file)) e.time = true ↔ _ at k
  by_cases a : phase x e = .during <;>
    simp [concerned,verified,k,a,and_assoc]




def expense (x : Input) (e : Item Loss) : Option (Phase × List Nat) :=
  if verified x e then
    (ruling x).map fun z => (phase x e,
      payLoss x.people z.1 e.what.byWhom e.what.causation e.what.full e.what.credit)
  else none

theorem expense_iff (x e v result) : expense x e = some (v,result) ↔
    verified x e = true ∧ phase x e = v ∧ ∃ s k, ruling x = some (s,k) ∧
      payLoss x.people s e.what.byWhom e.what.causation e.what.full e.what.credit = result := by
  cases h : ruling x with
  | none => simp [expense,h]
  | some pair =>
    obtain ⟨s,k⟩ := pair
    cases a : verified x e <;> simp [expense,a,h]



theorem recover_iff (x e v p n) : expense x e = some (v,[1,p,n]) ↔
    verified x e = true ∧ phase x e = v ∧
    (∃ ps, responsibility x = some ps ∧ p ∈ ps) ∧
    e.what.byWhom = p ∧ e.what.causation = some true ∧
    0 < e.what.full ∧ n + e.what.credit = e.what.full := by
  rw [expense_iff,liable_iff]
  constructor
  · rintro ⟨ok,d,s,k,r,h⟩
    obtain ⟨who,pos,rfl,link,rfl,diff⟩ := (loss_iff ..).mp h
    have bound := ((verified_iff ..).mp ok).2.2.2.2.2.2.2.2.2.2.1
    exact ⟨ok,d,⟨who,k,r⟩,rfl,link,pos,by omega⟩
  · rintro ⟨ok,d,⟨who,k,r⟩,rfl,link,pos,total⟩
    exact ⟨ok,d,.no,k,r,(loss_iff ..).mpr ⟨who,pos,rfl,link,rfl,by omega⟩⟩



theorem unresolved_iff (x : Input) (e : Item Loss) (v : Phase)
    (party : e.what.byWhom = x.people.named ∨ e.what.byWhom = x.people.principal)
    (pos : 0 < e.what.full) :
    (expense x e = some (v,[2,0,0]) ↔ verified x e = true ∧ phase x e = v ∧
      (∃ k, ruling x = some (.no,k)) ∧ e.what.causation = none) ∧
    (expense x e = some (v,[3,0,0]) ↔ verified x e = true ∧ phase x e = v ∧
      (∃ k, ruling x = some (.unknown,k)) ∧ e.what.causation ≠ some false) := by
  have own : (e.what.byWhom != x.people.named && e.what.byWhom != x.people.principal) = false := by
    rcases party with h|h <;> simp [h]
  have codes (s : Support) :
      (payLoss x.people s e.what.byWhom e.what.causation e.what.full e.what.credit =
        [2,0,0] ↔ s = .no ∧ e.what.causation = none) ∧
      (payLoss x.people s e.what.byWhom e.what.causation e.what.full e.what.credit =
        [3,0,0] ↔ s = .unknown ∧ e.what.causation ≠ some false) := by
    cases e.what.causation with
    | none => cases s <;> simp [payLoss,own,Nat.ne_of_gt pos]
    | some b => cases b <;> cases s <;> simp [payLoss,own,Nat.ne_of_gt pos]
  simp [expense_iff,fun s => (codes s).1,fun s => (codes s).2,and_assoc]
  constructor <;> intro _ _ <;>
    exact ⟨fun ⟨_,h,rfl,q⟩ => ⟨h,q⟩,fun ⟨h,q⟩ => ⟨_,h,rfl,q⟩⟩


theorem original_iff (x : Input) (e result) :
    observed x.file x.act x.cut e = some result ↔ expense x e = some (.during,result) := by
  by_cases c : concerned x.file x.act x.cut e = true
  · obtain ⟨ok,d⟩ := (during_iff ..).mp c
    obtain ⟨_,_,_,_,_,_,a,b,_⟩ := (verified_iff ..).mp ok
    have time : x.file.start.through x.cut = true := by
      simp only [Moment.through_iff] at a b ⊢
      omega
    cases j : Inaction.taken x.file x.act <;>
      simp [expense,observed,ruling,ok,c,time,j,d,Input.caseFile,Input.people]
  · have z := mt (during_iff ..).mpr c
    rw [expense_iff]
    exact ⟨fun h => by simp [observed,c] at h, fun h => False.elim (z ⟨h.1,h.2.1⟩)⟩



theorem retime (x e t) (a : verified x e = true)
    (b : verified x {e with time := t} = true) :
    (expense x e).map Prod.snd = (expense x {e with time := t}).map Prod.snd := by
  cases h : ruling x <;> simp [expense,a,b,h]

abbrev Line := Key × Option (Phase × List Nat)



def ledger (x : Input) (es : List (Item Loss)) : Option (List Line) :=
  if EventKeys.distinct (es.map Item.uid) && EventKeys.distinct (es.map (·.what.incident))
  then some (es.map fun e => (e.what.incident,expense x e)) else none

theorem ledger_iff (x es rows) : ledger x es = some rows ↔
    EventKeys.Unique (es.map Item.uid) ∧ EventKeys.Unique (es.map (·.what.incident)) ∧
      es.map (fun e => (e.what.incident,expense x e)) = rows := by
  unfold ledger
  split <;> simp_all [← EventKeys.distinct_iff,and_assoc]

theorem no_double {x es rows} (h : ledger x es = some rows) :
    EventKeys.Unique (rows.map Prod.fst) := by
  obtain ⟨_,u,rfl⟩ := (ledger_iff ..).mp h
  simpa only [List.map_map,Function.comp_def] using u

theorem entry_iff {x es rows} (h : ledger x es = some rows) (id v p n) :
    (id,some (v,[1,p,n])) ∈ rows ↔ ∃ e ∈ es, e.what.incident = id ∧
      verified x e = true ∧ phase x e = v ∧ (∃ ps, responsibility x = some ps ∧ p ∈ ps) ∧
      e.what.byWhom = p ∧ e.what.causation = some true ∧ 0 < e.what.full ∧
      n + e.what.credit = e.what.full := by
  obtain ⟨_,_,rfl⟩ := (ledger_iff ..).mp h
  simp only [List.mem_map,Prod.mk.injEq,recover_iff]

structure Report where
  ordersAndReceipts : List (Order × Bool × Option Review.Timing)
  groundsAndBalance : Option (Support × Nat)
  liableTo : Option (List Person)
  losses : Option (List Line)

def evaluate (x : Input) (m : Mail) (es : List (Item Loss)) : Report :=
  ⟨(orders x).map (fun o => (o,received x m o,performance x m o)),
    ruling x,responsibility x,ledger x es⟩

theorem notice_iff (x m es o b u) :
    (o,b,u) ∈ (evaluate x m es).ordersAndReceipts ↔
    o ∈ orders x ∧ received x m o = b ∧ performance x m o = u := by
  simp [evaluate,List.mem_map]
  exact ⟨fun ⟨_,h,rfl,g⟩ => ⟨h,g⟩,fun ⟨h,g⟩ => ⟨_,h,rfl,g⟩⟩

end Dogma.Guarantee.Pause.Standstill

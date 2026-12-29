import Dogma.RiskSlicePair
import Dogma.Refund
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 18000

namespace Dogma.RiskSlice
open Cession Offset Offset.Triangle Offset.Triangle.ByAssignment
open Offset.Triangle.ByAssignment.Current Offset.Triangle.ByAssignment.Current.Papers
open Offset.LocalKey




structure Input where
  history : History
  pact : Pact
  firstDoc : Option Document := none
  secondDoc : Option Document := none
  catalogue : Evidence := .unknown
  logComplete : Evidence := .yes
  deriving Repr

def refs (h : History) : List Context.Ref :=
  let m := h.first.f.price.event.move
  [(m.deal,m.key),label h.first] ++ (if h.extra.isSome then [label (second h)] else [])

def independent : Option Document → Option Document → Bool
  | some d, some e => d.n.uid != e.n.uid
  | _, _ => true

theorem distinct_iff (d e) :
    independent d e = true ↔ ∀ p q, d = some p → e = some q → p.n.uid ≠ q.n.uid := by
  cases d <;> cases e <;> simp [independent]

abbrev Response := Except LocalKey.Fault Papers.Actual
abbrev Check := Option (Except Context.Problem Response)

def inspectDoc (d : Input) (x : Docket) (q : Option Document) : Check :=
  q.map fun p => (Context.resolve (refs d.history) d.catalogue p).map (Local.answer x)

def readAmount : Check → Option Nat
  | none => some 0
  | some (.ok (.ok (.ok (.ok (.posted _ z))))) => some z.net
  | some (.ok (.ok (.ok (.ok .prohibited)))) | some (.ok (.ok (.ok (.ok .denied))))
  | some (.ok (.ok (.ok (.ok .early)))) | some (.ok (.ok (.ok (.ok .zero)))) => some 0
  | _ => none

def Refused (a : Response) :=
  a = .ok (.ok (.ok .prohibited)) ∨ a = .ok (.ok (.ok .denied)) ∨
  a = .ok (.ok (.ok .early)) ∨ a = .ok (.ok (.ok .zero))

def Effect (d : Input) (x : Docket) (q : Option Document) (n : Nat) :=
  (q = none ∧ n = 0) ∨ ∃ p r, q = some p ∧
    (∃ a, Context.Bound (refs d.history) d.catalogue p a ∧ {p with other := some a} = r) ∧
    ((∃ s z, Local.AcceptedAct x r s z ∧ z.net = n) ∨
      (Refused (Local.answer x r) ∧ n = 0))

theorem read_iff (d x q n) :
    readAmount (inspectDoc d x q) = some n ↔ Effect d x q n := by
  have formula (a : Response) :
      readAmount (some (.ok a)) = some n ↔
      (∃ s z, a = .ok (.ok (.ok (.posted s z))) ∧ z.net = n) ∨ (Refused a ∧ n = 0) := by
    match a with
    | .error _ | .ok (.error _) | .ok (.ok (.error _)) => simp [readAmount,Refused]
    | .ok (.ok (.ok e)) => cases e <;> simp [readAmount,Refused,eq_comm,and_assoc]
  cases q with
  | none => simp [Effect,inspectDoc,readAmount,eq_comm]
  | some p =>
    simp only [Effect,← Context.bound,← Local.allowed]
    cases h : Context.resolve (refs d.history) d.catalogue p with
    | error err => simp [inspectDoc,Except.map,h,readAmount]
    | ok r => simp [inspectDoc,Except.map,h,formula]

theorem effectFits {d x q n} (h : Effect d x q n) : Can x n := by
  rcases h with ⟨_,e⟩|⟨_,r,_,_,(⟨s,z,g,k⟩|⟨_,e⟩)⟩
  · exact .inl e
  · exact .inr ⟨r,s,z,g,k⟩
  · exact .inl e

def certain (x : Docket) :=
  match Local.opportunity x with
  | .ok (.ok (.ok .yes)) | .ok (.ok (.ok .no)) => true
  | _ => false

def Decided (x : Docket) :=
  Local.opportunity x = .ok (.ok (.ok .yes)) ∨ Local.opportunity x = .ok (.ok (.ok .no))

theorem certain_iff (x) : certain x = true ↔ Decided x := by
  unfold certain Decided
  match Local.opportunity x with
  | .error _ | .ok (.error _) | .ok (.ok (.error _)) => simp
  | .ok (.ok (.ok e)) => cases e <;> simp

def verified (h : History) : Option Share :=
  if separateRights h ∧ certain h.first ∧ certain (second h) then (title h.first).toOption
  else none

def Checked (h : History) (s : Share) :=
  separateRights h ∧ Decided h.first ∧ Decided (second h) ∧ title h.first = .ok s

theorem verified_iff (h s) : verified h = some s ↔ Checked h s := by
  simp only [verified,Checked,←certain_iff]
  cases title h.first <;> split <;> simp_all [Except.toOption,and_assoc]



def diagnostics (d : Input) :=
  let h := d.history
  (title h.first, Local.opportunity h.first, Local.opportunity (second h),
   decide (separateRights h), independent d.firstDoc d.secondDoc,
   inspectDoc d h.first d.firstDoc, inspectDoc d (second h) d.secondDoc)

structure Exposure where
  possible : Nat
  buyerMax : Nat
  sellerMax : Nat
  deriving Repr, DecidableEq

def exposure (h : History) (s : Share) (c : Cover) : Exposure :=
  let l := limits h s
  ⟨gross l,assumed l c,worst l c⟩

def Exact (h : History) (s : Share) (c : Cover) (e : Exposure) :=
  Peak h s (fun m n => m+n) e.possible ∧
  Peak h s (taken c) e.buyerMax ∧ Peak h s (burden c) e.sellerMax

theorem exposure_iff {h : History} {s} (t : title h.first = .ok s) (c e) :
    exposure h s c = e ↔ Exact h s c e := by
  cases e
  simp only [exposure,Exposure.mk.injEq,Exact,←gross_iff t,←assumed_iff t]
  exact and_congr Iff.rfl (and_congr Iff.rfl (maximum_iff t ..))

def forecast (d : Input) (r : Reading) : List (Facts × Exposure) :=
  match verified d.history with
  | none => []
  | some s => (worlds d.pact).map fun b =>
      (b,exposure d.history s (cover d.history s r d.pact b))

theorem forecast_iff (d r b e) : (b,e) ∈ forecast d r ↔ Compatible d.pact b ∧
    ∃ s, Checked d.history s ∧ Exact d.history s (cover d.history s r d.pact b) e := by
  simp only [←verified_iff]
  cases v : verified d.history with
  | none => simp [forecast,v]
  | some s =>
    have t := ((verified_iff ..).mp v).2.2.2
    simp [forecast,v,List.mem_map,worlds_iff,exposure_iff t]
    exact ⟨fun ⟨_,k,rfl,u⟩ => ⟨k,u⟩,fun ⟨k,u⟩ => ⟨_,k,rfl,u⟩⟩

structure Posting where
  one : Nat
  two : Nat
  deriving Repr, DecidableEq

def post (d : Input) (s : Share) : Option Posting := do
  guard (d.logComplete == .yes && d.catalogue != .conflict && independent d.firstDoc d.secondDoc)
  let m ← readAmount (inspectDoc d d.history.first d.firstDoc)
  let k ← readAmount (inspectDoc d (second d.history) d.secondDoc)
  return ⟨m,min k (pool d.history s - m)⟩



def Actual (d : Input) (s : Share) (p : Posting) :=
  d.logComplete = .yes ∧ d.catalogue ≠ .conflict ∧
  (∀ u v, d.firstDoc = some u → d.secondDoc = some v → u.n.uid ≠ v.n.uid) ∧
  Effect d d.history.first d.firstDoc p.one ∧
  ∃ k, Effect d (second d.history) d.secondDoc k ∧
    p.two ≤ k ∧ p.one + p.two ≤ pool d.history s ∧
    (p.two = k ∨ p.one + p.two = pool d.history s)

theorem canBounds {x s n} (t : title x = .ok s) (c : Can x n) :
    n ≤ s.acquired.b.units ∧ n ≤ x.f.counter.b.units := by
  rcases c with rfl|⟨q,b,z,g,rfl⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  have u := (Local.limitsRespected _ _ _ _ ((Local.allowed ..).mpr g)).2.1
  cases Except.ok.inj (u.symm.trans t)
  obtain ⟨a,k,_⟩ := (bound_iff ..).mp (fits g)
  exact ⟨a,k⟩

theorem post_iff {d : Input} {s} (t : title d.history.first = .ok s) (p : Posting) :
    post d s = some p ↔ Actual d s p := by
  simp only [post,guard,bind,Option.bind_eq_some,Actual,←distinct_iff]
  have ok : ∀ m, Effect d d.history.first d.firstDoc m → m ≤ pool d.history s := by
    intro m e
    obtain ⟨a,k⟩ := canBounds t (effectFits e)
    unfold pool
    split <;> omega
  cases p with
  | mk x y =>
    simp [read_iff,Bool.and_eq_true,and_assoc]
    intro _ _ _
    constructor
    · rintro ⟨m,g,k,c,rfl,rfl⟩
      have := ok m g
      exact ⟨g,k,c,by omega,by omega,by omega⟩
    · rintro ⟨g,k,c,f,w,v⟩
      exact ⟨x,g,k,c,rfl,by omega⟩

theorem attainable {d : Input} {s p} (t : title d.history.first = .ok s) (a : Actual d s p) :
    Joint d.history s p.one p.two := by
  obtain ⟨_,_,_,g,k,c,f,w,_⟩ := a
  exact (joint_iff t ..).mp ⟨(capacity_iff t _).mpr (effectFits g),
    Nat.le_trans f ((capacity_iff ((common d.history).1.trans t) _).mpr (effectFits c)),w⟩

structure Result where
  risk : Exposure
  actual : Posting
  buyer : Nat
  seller : Nat
  left : Nat
  firstBalance : Nat
  secondBalance : Option Nat
  deriving Repr, DecidableEq

def result (h : History) (s : Share) (c : Cover) (v : Posting) : Result :=
  let a := v.one
  let b := v.two
  ⟨exposure h s c,v,taken c a b,burden c a b,s.acquired.b.units - (a+b),
   h.first.f.counter.b.units - (a + if h.extra.isNone then b else 0),
   h.extra.map fun y => y.claim.b.units - b⟩


def evaluate (d : Input) (r : Reading) : List (Facts × Result) :=
  match verified d.history with
  | none => []
  | some s =>
    match post d s with
    | none => []
    | some v => (worlds d.pact).map fun b =>
        (b,result d.history s (cover d.history s r d.pact b) v)


def Split (c : Cover) (v : Posting) (buyer seller : Nat) :=
  let a := min v.one c.one
  let b := min v.two (if c.shared then c.one - a else c.two)
  buyer = a + b ∧ buyer + seller = v.one + v.two

theorem split_iff (c v buyer seller) :
    taken c v.one v.two = buyer ∧ burden c v.one v.two = seller ↔ Split c v buyer seller := by
  obtain ⟨a,b,_⟩ := shares c v.one v.two
  simp only [Split,←a]
  omega

def Ledger (h : History) (s : Share) (o : Result) :=
  o.left + o.actual.one + o.actual.two = s.acquired.b.units ∧
  match h.extra with
  | none => o.firstBalance + o.actual.one + o.actual.two = h.first.f.counter.b.units ∧
      o.secondBalance = none
  | some y => o.firstBalance + o.actual.one = h.first.f.counter.b.units ∧
      ∃ k, o.secondBalance = some k ∧ k + o.actual.two = y.claim.b.units

theorem ledger_iff {h s v} (ok : Joint h s v.one v.two)
    (t : title h.first = .ok s) (o : Result) (e : v = o.actual) :
    s.acquired.b.units - (v.one + v.two) = o.left ∧
    h.first.f.counter.b.units - (v.one + if h.extra.isNone then v.two else 0) = o.firstBalance ∧
    (h.extra.map fun y => y.claim.b.units - v.two) = o.secondBalance ↔ Ledger h s o := by
  subst v
  obtain ⟨a,b,_⟩ := (joint_iff t ..).mpr ok
  have lx := (canBounds t ((capacity_iff t _).mp a)).2
  have ly := (canBounds ((common h).1.trans t)
    ((capacity_iff ((common h).1.trans t) _).mp b)).2
  obtain ⟨_,p,k⟩ := ok
  unfold Ledger
  cases g : h.extra with
  | none =>
    specialize k g
    simp only [Option.isNone,if_true,Option.map]
    constructor
    · rintro ⟨g1,g2,g3⟩
      exact ⟨by omega,by omega,g3.symm⟩
    · rintro ⟨g1,g2,g3⟩
      exact ⟨by omega,by omega,g3.symm⟩
  | some y =>
    simp only [second,g] at ly
    simp only [Option.isNone,Bool.false_eq_true,if_false,Option.map]
    constructor
    · rintro ⟨u,w,q⟩
      exact ⟨by omega,by omega,_,q.symm,by omega⟩
    · rintro ⟨u,w,z,q,l⟩
      exact ⟨by omega,by omega,by rw [q];congr;omega⟩

def Admissible (d : Input) (r : Reading) (b : Facts) (o : Result) :=
  Compatible d.pact b ∧ ∃ s, Checked d.history s ∧ Actual d s o.actual ∧
    Exact d.history s (cover d.history s r d.pact b) o.risk ∧
    Split (cover d.history s r d.pact b) o.actual o.buyer o.seller ∧ Ledger d.history s o

theorem result_iff {d : Input} {s v} (t : title d.history.first = .ok s)
    (q : Actual d s v) (c : Cover) (o : Result) :
    result d.history s c v = o ↔
    v = o.actual ∧ Exact d.history s c o.risk ∧
    Split c o.actual o.buyer o.seller ∧ Ledger d.history s o := by
  have k := attainable t q
  have components (x y : Result) : x = y ↔
      x.risk = y.risk ∧ x.actual = y.actual ∧ x.buyer = y.buyer ∧ x.seller = y.seller ∧
      x.left = y.left ∧ x.firstBalance = y.firstBalance ∧ x.secondBalance = y.secondBalance := by
    cases x; cases y; simp
  rw [components]
  simp only [result]
  rw [and_left_comm, exposure_iff t]
  apply and_congr_right
  intro g
  rw [← ledger_iff k t o g,←split_iff]
  simp only [g,and_assoc]

theorem evaluate_iff (d r b o) : (b,o) ∈ evaluate d r ↔ Admissible d r b o := by
  unfold Admissible
  simp only [←verified_iff]
  cases t : verified d.history with
  | none => simp [evaluate,t]
  | some s =>
    have u := ((verified_iff ..).mp t).2.2.2
    simp only [Option.some.injEq,exists_eq_left',←post_iff u]
    cases a : post d s with
    | none => simp [evaluate,t,a]
    | some v =>
      simp only [evaluate,t,a,List.mem_map,Prod.mk.injEq,worlds_iff,Option.some.injEq,
        result_iff u ((post_iff u _).mp a)]
      constructor
      · rintro ⟨_,p,rfl,k⟩
        exact ⟨p,k⟩
      · rintro ⟨p,k⟩
        exact ⟨b,p,rfl,k⟩

theorem conservation {d r b o} (g : (b,o) ∈ evaluate d r) :
    ∃ s, title d.history.first = .ok s ∧
      paid d.history.first.f.price + s.prior.b.units + o.left + o.buyer + o.seller =
        d.history.first.f.price.initial.b.units ∧
      Ledger d.history s o ∧ o.seller ≤ o.risk.sellerMax ∧ o.buyer ≤ o.risk.buyerMax ∧
      o.actual.one + o.actual.two ≤ o.risk.possible := by
  obtain ⟨_,s,⟨_,_,_,t⟩,q,⟨all_,buy,sell⟩,sp,ledger⟩ := (evaluate_iff ..).mp g
  have j := attainable t q
  obtain ⟨_,_,_,_,w,c⟩ := ((title_iff ..).mp t).2.2
  have price := (Triangle.conservation _ _ _ ((acquire_iff ..).mpr ⟨w,c⟩)).1
  have sum := sp.2
  obtain ⟨ba,sa⟩ := (split_iff ..).mpr sp
  have bal := ledger.1
  exact ⟨s,t,by omega,ledger,sa ▸ sell.2 _ _ j,ba ▸ buy.2 _ _ j,all_.2 _ _ j⟩

theorem unaffected {d e : Input} {r v b f o w}
    (h : d.history = e.history) (x : d.firstDoc = e.firstDoc)
    (y : d.secondDoc = e.secondDoc) (cat : d.catalogue = e.catalogue)
    (g : (b,o) ∈ evaluate d r) (k : (f,w) ∈ evaluate e v) :
    o.actual = w.actual ∧ o.left = w.left ∧ o.firstBalance = w.firstBalance ∧
    o.secondBalance = w.secondBalance ∧ o.risk.possible = w.risk.possible := by
  obtain ⟨_,s,ds,a,ex,_,u⟩ := (evaluate_iff ..).mp g
  obtain ⟨_,z,ez,c,q,_,l⟩ := (evaluate_iff ..).mp k
  have t := ds.2.2.2
  have j := ez.2.2.2
  rw [←h,t] at j
  cases Except.ok.inj j
  have eq : post d s = post e s := by
    simp only [post,inspectDoc,h,x,y,cat,a.1,c.1]
  have same := Option.some.inj (((post_iff t _).mpr a).symm.trans
    (eq.trans ((post_iff (h ▸ t : title e.history.first = .ok s) _).mpr c)))
  rw [←h] at l q
  have i := (ledger_iff (attainable t a) t _ rfl).mpr u
  have m := (ledger_iff (attainable t a) t _ same).mpr l
  exact ⟨same,i.1.symm.trans m.1,i.2.1.symm.trans m.2.1,
    i.2.2.symm.trans m.2.2,peakUnique ex.1 q.1⟩





namespace Money

structure EvidenceFile where
  transfer : Move
  pricePaid : Nat
  valuation : Return.Allocation


  finalLoss : Evidence
  complete : Evidence
  findings : List (Accepted × Warranty.Finding)

  costs : List (Accepted × Return.Cost)

def grounds (d : Input) (r : Reading) (b : Facts) (o : Result) :=
  let x := d.history.first
  let a := o.actual.one - allowance r d.pact b x (o.left + o.actual.one + o.actual.two)
  if d.history.extra.isNone then
    if o.seller = 0 then [] else [named x.f]
  else
    (if a = 0 then [] else [named x.f]) ++
    (if a < o.seller then [named (second d.history).f] else [])

def supports (x : Docket) (e : EvidenceFile) (a : Accepted) (day : Nat) :=
  e.findings.any fun w =>
    normalize w.1 == a && w.2.why == .objection a.opposite.key &&
    Warranty.reaches x.f.price.event.move day x.known.day w.2

theorem supports_iff (x e a day) : supports x e a day = true ↔
    ∃ w ∈ e.findings, normalize w.1 = a ∧ w.2.why = .objection a.opposite.key ∧
      Warranty.reaches x.f.price.event.move day x.known.day w.2 = true := by
  simp [supports,List.any_eq_true,Bool.and_eq_true,and_assoc]

def documented (x : Docket) (e : EvidenceFile) (gs : List Accepted) :=
  e.transfer == x.f.price.event.move && e.finalLoss == .yes && e.complete == .yes &&
  !gs.isEmpty && gs.all (fun a => supports x e a x.instant.day) &&
  e.costs.all fun v =>
    let a := normalize v.1
    decide (a ∈ gs) && supports x e a v.2.incurred && decide (v.2.anyway ≤ v.2.expense) &&
    Return.eligible x.f.price.event.move [.objection a.opposite.key] x.instant.day x.known.day v.2

def Supported (x : Docket) (e : EvidenceFile) (gs : List Accepted) :=
  e.transfer = x.f.price.event.move ∧ e.finalLoss = .yes ∧ e.complete = .yes ∧ gs ≠ [] ∧
  (∀ a ∈ gs, supports x e a x.instant.day = true) ∧
  ∀ v ∈ e.costs, normalize v.1 ∈ gs ∧ supports x e (normalize v.1) v.2.incurred = true ∧
    v.2.anyway ≤ v.2.expense ∧ v.2.assignment = x.f.price.event.move ∧
    v.2.about = x.f.price.event.move.key ∧ v.2.cause = .objection v.1.opposite.key ∧
    v.2.incurred ≤ x.instant.day ∧ v.2.known ≤ x.known.day

theorem documented_iff (x e gs) : documented x e gs = true ↔ Supported x e gs := by
  have h : gs.isEmpty = false ↔ gs ≠ [] := by cases gs <;> simp [List.isEmpty]
  simp [documented,Supported,List.all_eq_true,Bool.and_eq_true,h,Return.eligible,and_assoc]
  intro _ _ _ _ _
  rfl

def assess (d : Input) (r : Reading) (b : Facts) (o : Result) (e : EvidenceFile) : Return.Result :=
  if o.seller = 0 then .outside
  else if documented d.history.first e (grounds d r b o) then
    let size := o.left + o.actual.one + o.actual.two
    match (Return.refund e.valuation e.pricePaid size o.seller).bind
        (Return.calculate e.transfer (e.costs.map Prod.snd)) with
    | some (p,l) => .due p l
    | none => .assess
  else .assess

def Due (d : Input) (r : Reading) (b : Facts) (o : Result) (e : EvidenceFile) (p l : Nat) :=
  let size := o.left + o.actual.one + o.actual.two
  let xs := e.costs.map Prod.snd
  0 < o.seller ∧ Supported d.history.first e (grounds d r b o) ∧
  (0 < size ∧ o.seller ≤ size ∧ Return.Value e.pricePaid size o.seller p e.valuation) ∧
  Many.Distinct (xs.map Return.Cost.id) ∧
  (∀ x ∈ xs, e.transfer.date.day ≤ x.incurred ∧ x.incurred ≤ x.known ∧
    x.included ≤ x.expense - x.anyway) ∧
  Return.sum Return.Cost.included xs ≤ p ∧
  l + Return.sum Return.Cost.included xs = Return.sum (fun x => x.expense - x.anyway) xs

theorem due_iff (d r b o e p l) :
    assess d r b o e = .due p l ↔ Due d r b o e p l := by
  have out (u : Option (Nat × Nat)) :
      (match u with | some (v,w) => Return.Result.due v w | none => .assess) = .due p l ↔
        u = some (p,l) := by
    cases u with
    | none => simp
    | some x => cases x; simp
  by_cases z : o.seller = 0
  · simp [assess,Due,z]
  have pos := Nat.pos_of_ne_zero z
  cases h : documented d.history.first e (grounds d r b o) with
  | false => simp [assess,z,h,Due,←documented_iff]
  | true =>
    simp only [assess,z,if_false,h,if_true,out,Option.bind_eq_some,Return.valuation,
      Return.no_overlap,Due,←documented_iff,pos,true_and]
    exact ⟨fun ⟨_,v,g,q,i,rfl,j⟩ => ⟨v,g,q,i,j⟩,
      fun ⟨v,g,q,i,j⟩ => ⟨p,v,g,q,i,rfl,j⟩⟩

def demand (d : Input) (r : Reading) (e : EvidenceFile) :=
  (evaluate d r).map fun (b,o) => (b,o,assess d r b o e)

theorem demand_iff (d r e b o p l) :
    (b,o,Return.Result.due p l) ∈ demand d r e ↔ Admissible d r b o ∧ Due d r b o e p l := by
  rw [←evaluate_iff,←due_iff]
  simp only [demand,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨⟨_,_⟩,a,rfl,rfl,v⟩ => ⟨a,v⟩,fun ⟨a,v⟩ => ⟨(b,o),a,rfl,rfl,v⟩⟩

end Money



def interpretation (d : Input) (number : Nat) (asCap : Bool) : Input :=
  {d with pact := {d.pact with limit := if asCap then some number else none}}

def alternatives (d : Input) (r : Reading) (number : Nat) (asCap : Evidence) :=
  asCap.options.bind fun v =>
    (evaluate (interpretation d number v) r).map fun z => (v,z)

theorem alternatives_iff (d r number asCap v b o) :
    (v,b,o) ∈ alternatives d r number asCap ↔ asCap.allows v = true ∧
      Admissible (interpretation d number v) r b o := by
  simp only [alternatives,member,Evidence.option_iff,List.mem_map,Prod.mk.injEq]
  rw [←evaluate_iff]
  exact ⟨fun ⟨_,a,_,e,rfl,rfl⟩ => ⟨a,e⟩,fun ⟨a,e⟩ => ⟨_,a,_,e,rfl,rfl⟩⟩



theorem oneRight {d r b o} (g : (b,o) ∈ evaluate d r) (same : d.history.extra = none) :
    ∃ s, title d.history.first = .ok s ∧
      let k := allowance r d.pact b d.history.first s.acquired.b.units
      o.risk.buyerMax = min o.risk.possible k ∧ o.risk.sellerMax = o.risk.possible - k ∧
      o.buyer = min (o.actual.one + o.actual.two) k ∧ o.seller = o.actual.one + o.actual.two - k := by
  obtain ⟨_,s,⟨_,_,_,t⟩,_,exactRisk,sp,_⟩ := (evaluate_iff ..).mp g
  let c := cover d.history s r d.pact b
  have full := (exposure_iff t c _).mpr exactRisk
  obtain ⟨a,k⟩ := (split_iff ..).mpr sp
  have shared : c.shared = true := by simp [c,cover,same]
  have e : o.risk.sellerMax = o.risk.possible - c.one := by
    obtain ⟨_,_,u,v⟩ := extremes (limits d.history s)
    rw [←full]
    simp only [exposure,worst,burden,shared,if_true,u,v,gross,Nat.max_self]
  have f : o.risk.buyerMax = min o.risk.possible c.one := by
    rw [←full]
    simp only [exposure,assumed,shared,if_true]
  change taken c _ _ = _ at a
  change burden c _ _ = _ at k
  simp only [taken,burden,shared,if_true] at a k
  refine ⟨s,t,f,e,?_,k.symm⟩
  change o.buyer = min _ c.one
  omega

theorem explicitLimit {d b o} (g : (b,o) ∈ evaluate d .byTitle)
    (same : d.history.extra = none) (yes : assents b = true)
    (name : normalize d.pact.subject = named d.history.first.f)
    {k : Nat} (limit : d.pact.limit = some k) :
    o.risk.buyerMax = min o.risk.possible k ∧ o.risk.sellerMax = o.risk.possible - k ∧
    o.buyer = min (o.actual.one + o.actual.two) k ∧ o.seller = o.actual.one + o.actual.two - k := by
  obtain ⟨_,_,f⟩ := oneRight g same
  simpa [allowance,yes,name,limit] using f

theorem oneUnit {d b o} (g : (b,o) ∈ evaluate d .byTitle)
    (same : d.history.extra = none) (yes : assents b = true)
    (name : normalize d.pact.subject = named d.history.first.f)
    (limit : d.pact.limit = some 1) :
    (0 < o.risk.sellerMax ↔ 1 < o.risk.possible) ∧
    (0 < o.seller ↔ 1 < o.actual.one + o.actual.two) ∧ o.buyer ≤ 1 := by
  obtain ⟨_,p,a,v⟩ := explicitLimit g same yes name limit
  omega



theorem noAssent {d r b o} (g : (b,o) ∈ evaluate d r) (no : b.agreed = false) :
    o.risk.sellerMax = o.risk.possible ∧ o.risk.buyerMax = 0 ∧
    o.seller = o.actual.one + o.actual.two ∧ o.buyer = 0 := by
  obtain ⟨_,s,_,_,ex,sp,_⟩ := (evaluate_iff ..).mp g
  let c := cover d.history s r d.pact b
  have both : c.one = 0 ∧ c.two = 0 := by simp [c,cover,allowance,assents,no]
  have eq : burden c = fun x y => x+y := by
    funext x y
    simp [burden,both.1,both.2]
  have null : taken c = fun _ _ => 0 := by funext x y; simp [taken,eq]
  have seller : Peak d.history s (burden c) o.risk.sellerMax := ex.2.2
  have buyer : Peak d.history s (taken c) o.risk.buyerMax := ex.2.1
  rw [eq] at seller
  obtain ⟨i,j,_,k⟩ := buyer.1
  rw [null] at k
  have parts := (split_iff c _ _ _).mpr sp
  rw [null,eq] at parts
  exact ⟨peakUnique seller ex.1,k.symm,parts.2.symm,parts.1.symm⟩




def general (h : History) : Option Nat :=
  (verified h).map fun s => gross (limits h s)

theorem general_iff (h n) :
    general h = some n ↔ ∃ s, Checked h s ∧ Peak h s (fun x y => x+y) n := by
  simp only [←verified_iff]
  cases v : verified h with
  | none => simp [general,v]
  | some s => simp [general,v,gross_iff ((verified_iff ..).mp v).2.2.2]



theorem previous {d b e} (g : (b,e) ∈ forecast d .byTitle)
    (same : d.history.extra = none) (noCap : d.pact.limit = none) :
    0 < e.sellerMax ↔ Local.risk d.history.first .accepted [d.pact.subject] (assents b) =
      .ok (.ok (.ok .yes)) := by
  obtain ⟨_,s,⟨_,_,_,t⟩,ex⟩ := (forecast_iff ..).mp g
  let c := cover d.history s .byTitle d.pact b
  let l := limits d.history s
  have f := (exposure_iff t c _).mpr ex
  have eq : e.sellerMax = gross l - c.one := by
    obtain ⟨_,_,a,k⟩ := extremes l
    have sh : c.shared = true := by simp [c,cover,same]
    rw [←f]
    change worst l c = _
    simp only [worst,burden,sh,if_true,a,k,gross,Nat.max_self]
  have sc : second d.history = d.history.first := by simp [second,same]
  have can : Can d.history.first (capacity d.history.first s) :=
    (capacity_iff t _).mp (Nat.le_refl _)
  obtain ⟨a,j⟩ := canBounds t can
  rw [eq,←legacy t _ _ noCap]
  simp only [gross,l,limits,sc,pool,same,Option.isSome,Bool.false_eq_true,if_false,
    c,cover,allowance,noCap,Option.getD]
  split <;> omega

end Dogma.RiskSlice

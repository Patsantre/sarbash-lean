import Dogma.MarketObjectPrices




set_option autoImplicit false
namespace Dogma.Injury.Replace.MarketObject



def linked (time : Timing) (f : File) (d : NewDeal) :=
  let c := f.original
  d.source == c.duty.key && d.contract != c.duty.deal && d.victim == c.duty.creditor &&
  d.seller != d.victim && d.seller != c.duty.debtor && d.currency == c.currency &&
  decide (0 < d.qty) && decide (d.qty ≤ c.duty.units) &&
  d.replaces == .yes && d.comparable == .yes && d.agreed.through f.cut &&
  d.agreed.through d.known && d.known.through f.seen && whenMade time c d &&
  d.oldDeal == c.duty.deal && d.before == c.duty.object

theorem originalDeal (time f d) :
    alternative time f.original d f.cut f.seen = true ↔
      linked time f d = true ∧ alike d.before d.product = true := by
  change (linked time f d && alike d.before d.product) = true ↔ _
  rw [Bool.and_eq_true]

def substitute (time : Timing) (f : File) (d : NewDeal) :=
  linked time f d && isRight d.product && confirmed f d.product (signing d)

def Timely (time : Timing) (c : Contract) (d : NewDeal) : Prop :=
  match time with
  | .subsequent => c.stopped.through d.agreed = true
  | .fromBreach => ∃ t, c.incident = some t ∧ t.through d.agreed = true

theorem timely_iff (time c d) : whenMade time c d = true ↔ Timely time c d := by
  cases time with
  | subsequent => rfl
  | fromBreach => cases h : c.incident <;> simp [Timely, whenMade, h, Option.any]

def Bargain (time : Timing) (f : File) (d : NewDeal) : Prop :=
  let c := f.original
  d.source = c.duty.key ∧ d.contract ≠ c.duty.deal ∧ d.victim = c.duty.creditor ∧
  d.seller ≠ d.victim ∧ d.seller ≠ c.duty.debtor ∧ d.currency = c.currency ∧
  d.qty = 1 ∧ d.replaces = .yes ∧ d.comparable = .yes ∧ d.agreed.through f.cut = true ∧
  d.agreed.through d.known = true ∧ d.known.through f.seen = true ∧ Timely time c d ∧
  d.oldDeal = c.duty.deal ∧ d.before = c.duty.object ∧ (∃ j, d.product = .right j) ∧
  Assessed f d.product (.agreement d.contract d.victim d.seller d.agreed)

theorem substitute_iff (time f d) (one : f.original.duty.units = 1) :
    substitute time f d = true ↔ Bargain time f d := by
  have qty (P : Prop) : (0 < d.qty ∧ d.qty ≤ 1 ∧ P) ↔ d.qty = 1 ∧ P := by
    rw [← and_assoc]
    exact and_congr ⟨fun h => Nat.le_antisymm h.2 h.1, fun h => by rw [h]; decide⟩ Iff.rfl
  simp [substitute, linked, one, right_iff, timely_iff, confirmed_iff, signing,
    Bargain, and_assoc, qty]

def Cause (c : Contract) : Prop :=
  c.early = true ∧ c.caused = .yes ∧
  ∃ t, c.incident = some t ∧ c.venue.born.through t = true ∧ t.through c.stopped = true

def Background (f : File) : Prop :=
  let c := f.original
  c.duty.basis = .agreement ∧ c.duty.conduct = .doAct ∧
  c.duty.debtor ≠ c.duty.creditor ∧ c.venue.claim = c.duty ∧
  c.venue.born.through c.stopped = true ∧
  (∀ d, c.incident = some d → c.venue.born.through d = true ∧ d.through c.stopped = true) ∧
  c.stopped.through c.known = true ∧ c.known.through f.seen = true ∧
  c.stopped.through f.cut = true ∧ f.cut.through f.seen = true


def Result (r : Request) (f : File) (z : Report) : Prop :=
  Background f ∧
    ((∃ d, f.access = .agreed d ∧ Cause f.original ∧ r.plan ≠ .spotOnly ∧
        Bargain r.time f d ∧ z = ⟨1,0,0,d.each - f.original.each,none⟩) ∨
     (f.access = .absent ∧ (r.context = .isolated ∨ Cause f.original) ∧
        ((r.plan = .deals ∧ z = ⟨0,0,1,0,none⟩) ∨
         (r.plan ≠ .deals ∧ ∃ i, Current f i ∧
          z = ⟨0,1,0,i.price + i.costs - f.original.each,some i⟩))))

private def rights (r : Request) (f : File) : List Report :=
  let c := f.original
  if supported .explanation c && history c f.cut f.seen then
    match f.access with
    | .uncertain => []
    | .agreed d =>
      if test c && r.plan != .spotOnly && substitute r.time f d then
        [calculate r c d.qty (d.qty*d.each) none]
      else []
    | .absent =>
      if marketAvailable r.context c then
        if r.plan = .deals then [calculate r c 0 0 none]
        else (indices f).map (fun i => calculate r c 0 0 (some i))
      else []
  else []


def evaluate (r : Request) (f : File) : List Report :=
  if r.reading == .explanation && isRight f.original.duty.object &&
      f.original.duty.units == 1 then rights r f
  else run r f.original f.cut f.seen f.access f.quotes (f.route.bind Transit.read)

theorem quotation (r f) (h : r.reading = .quotation) :
    evaluate r f = run r f.original f.cut f.seen f.access f.quotes (f.route.bind Transit.read) := by
  simp [evaluate,h]

theorem ordinary (r f) (h : isRight f.original.duty.object = false) :
    evaluate r f = run r f.original f.cut f.seen f.access f.quotes (f.route.bind Transit.read) := by
  simp [evaluate,h]

theorem background_iff (f : File) :
    (supported .explanation f.original && history f.original f.cut f.seen) = true ↔
    Background f := by
  simp [supported, chronology, Background, and_assoc]

theorem dealAmount (r c) (d : NewDeal) (one : c.duty.units = 1) (qty : d.qty = 1) :
    calculate r c d.qty (d.qty * d.each) none =
      ⟨1,0,0,d.each - c.each,none⟩ := by
  simp [calculate, gap, one, qty]

theorem currentAmount (r c i) (one : c.duty.units = 1) :
    calculate r c 0 0 (some i) = ⟨0,1,0,i.price + i.costs - c.each,some i⟩ := by
  cases pool : r.pool <;> simp [calculate, sum, gap, pool, one]

theorem evaluate_iff (r : Request) (f : File) (z : Report) (key : Key)
    (author : r.reading = .explanation) (obj : f.original.duty.object = .right key)
    (one : f.original.duty.units = 1) :
    z ∈ evaluate r f ↔ Result r f z := by
  have use : evaluate r f = rights r f := by simp [evaluate, author, obj, isRight, one]
  rw [use]
  simp only [rights, Price.on, background_iff, Result]
  apply and_congr_right
  intro _
  cases f.access with
  | uncertain => simp
  | agreed d =>
    simp [Price.on, origin, Cause, substitute_iff _ _ _ one, and_assoc]
    intro _ _ _ _ _ _ _ b
    obtain ⟨_,_,_,_,_,_,qty,_⟩ := b
    rw [dealAmount _ _ _ one qty]
  | absent =>
    by_cases m : r.plan = .deals
    · simp [m, Price.on, marketAvailable, origin, Cause, calculate, gap, one, and_assoc]
    · simp [m, Price.on, marketAvailable, origin, Cause, List.mem_map,
        indices_iff, currentAmount _ _ _ one, and_assoc, eq_comm (a:=z)]



def fromTerms (c : Contract) (x : Object) (a : Elsewhere) : Transit :=
  ⟨⟨a.against,c.duty.creditor,c.duty.debtor,a.onDate,a.currency,x⟩,a.fromPlace,
   a.destination,a.absent,a.reasonable,a.known,some a.freight,some a.other⟩

theorem quoteLegacy (r : Request) (f : File) (x : Object) (a : Option Elsewhere)
    (mode : r.reading = .quotation) :
    evaluate r {f with route := a.map (fromTerms f.original x)} =
    run r f.original f.cut f.seen f.access f.quotes a := by
  rw [quotation _ _ mode]
  cases a <;> rfl

theorem quoteRight (r : Request) (f : File) (key : Key)
    (mode : r.reading = .quotation) (obj : f.original.duty.object = .right key) :
    evaluate r f = [] := by
  rw [quotation _ _ mode]
  simp [run, supported, mode, obj, named]

theorem uncertain (r : Request) (f : File) (h : f.access = .uncertain) :
    evaluate r f = [] := by
  simp [evaluate, rights, run, isolated, h]


def Difference (base price costs n : Nat) : Prop :=
  (n = 0 ∧ price + costs ≤ base) ∨ (0 < n ∧ n + base = price + costs)

theorem bargain_iff (r : Request) (f : File) (d : NewDeal) (key n : Nat)
    (author : r.reading = .explanation) (obj : f.original.duty.object = .right key)
    (one : f.original.duty.units = 1) (signed : f.access = .agreed d) :
    Report.mk 1 0 0 n none ∈ evaluate r f ↔
    Background f ∧ Cause f.original ∧ r.plan ≠ .spotOnly ∧ Bargain r.time f d ∧
    Difference f.original.each d.each 0 n := by
  rw [evaluate_iff r f _ key author obj one]
  have num := extra f.original.each d.each 0 n
  simp only [gap, Nat.add_zero] at num
  simp [Result, signed, Difference, ← num]
  intros
  exact eq_comm

theorem index_iff (r : Request) (f : File) (i : Index) (key n : Nat)
    (author : r.reading = .explanation) (obj : f.original.duty.object = .right key)
    (one : f.original.duty.units = 1) :
    Report.mk 0 1 0 n (some i) ∈ evaluate r f ↔
    Background f ∧ f.access = .absent ∧ (r.context = .isolated ∨ Cause f.original) ∧
    r.plan ≠ .deals ∧ Current f i ∧ Difference f.original.each i.price i.costs n := by
  rw [evaluate_iff r f _ key author obj one]
  have num := extra f.original.each i.price i.costs n
  simp only [gap] at num
  simp [Result, Difference, ← num]
  intros
  exact eq_comm



theorem volume (r : Request) (f : File) (z : Report) (h : z ∈ evaluate r f) :
    z.replaced + z.indexed + z.uncovered = f.original.duty.units := by
  by_cases scope : (r.reading == .explanation && isRight f.original.duty.object &&
      f.original.duty.units == 1) = true
  · simp only [Bool.and_eq_true, beq_iff_eq, right_iff] at scope
    obtain ⟨⟨author, key, obj⟩, one⟩ := scope
    obtain ⟨_, result⟩ := (evaluate_iff r f z key author obj one).mp h
    rcases result with ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,⟨_,rfl⟩ | ⟨_,_,_,rfl⟩⟩ <;> exact one.symm
  · rw [evaluate, if_neg scope] at h
    exact noDuplicate _ _ _ _ _ _ _ _ h

end Dogma.Injury.Replace.MarketObject

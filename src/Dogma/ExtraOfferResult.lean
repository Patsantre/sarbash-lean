import Dogma.ExtraOfferScope




set_option autoImplicit false
namespace Dogma.Foreign.PartialDefence.Before.ExtraOffer
open Actor PersonalOffer

structure Report where
  book : Outcome
  proposal : Item Delivery
  response : Option Reply
  excessOffered : Nat
  package : Verdict
  canSeparateOrExact : Bool
  rejectedDue : Bool
  toAccept : Nat
  inDelay : Nat
  refusalAllowed : Option Bool

def report (v : Reading) (m : Measure) (a : Ledger) (s : Context)
    (f : File) (r : Option Reply) : Report :=
  let t := f.t
  let w := whole m t
  let n := t.frame.principal.units
  ⟨record a r w,t.frame.proposal,r,t.frame.proposal.what.units - n,w,accessible t s,
    r.any (includes t s),if duty v t s then n else 0,if late v f s r then n else 0,
    overall v m t s r⟩

def dated (s : Context) (r : Option Reply) :=
  s.cured.all fun c => r.any fun x => x.time.earlier c

def Dated (s : Context) (r : Option Reply) :=
  ∀ c, s.cured = some c → ∃ x, r = some x ∧ x.time.earlier c = true

theorem dated_iff (s r) : dated s r = true ↔ Dated s r := by
  cases e : s.cured <;> cases r <;> simp [dated,Dated,e,Option.any,Option.all]

def run (v : Reading) (m : Measure) (a : Ledger) (o : Option File) (s : Context) := do
  let (f,r) ← scan a o
  if located f.t s && dated s r then some (report v m a s f r) else none




def BookLaw (a : Ledger) (r : Option Reply) (w : Verdict) (b : Outcome) :=
  b.grounds = current a ∧ b.learned = known a ∧
  b.demands = a.principal.answer :: (direct a).toList.map Bond.answer ∧
  b.receipt = some (⟨r.map (·.what.act),(r.map (·.what.act)).bind (permission w false),
    some a.principal.answer⟩,⟨0,a.principal.units,0⟩)

def PackageLaw (m : Measure) (a : Ledger) (t : Tender) (w : Verdict) :=
  (w = .required ↔ Clear t ∧ t.frame.proposal.what.units = a.principal.units) ∧
  (w = .mayRefuse ↔ ¬ Clear t ∨ Over t ∧ m = .exactOnly) ∧
  (w = .unresolved ↔ Clear t ∧ Over t ∧ m = .reserve)

def ScopeLaw (m : Measure) (t : Tender) (s : Context) (r : Option Reply)
    (g : Option Bool) : Prop :=
  match r with
  | none => g = none
  | some x =>
    (g = some false ↔ Denied t s x ∧ Clear t) ∧
    (g = some true ↔ (¬ Clear t ∨ Over t ∧ m = .exactOnly) ∧ ¬ (Denied t s x ∧ Clear t)) ∧
    (g = none ↔ (Clear t ∧ Over t ∧ m = .reserve) ∧ ¬ (Denied t s x ∧ Clear t))

def AmountLaw (n x : Nat) (p : Prop) := (x = n ↔ p) ∧ (x = 0 ∨ x = n)



def Entitled (a : Ledger) (d : Demand) :=
  Owes a.principal d.against d.byWhom d.conduct d.object d.quantity ∨
    ∃ p, a.contract = some p ∧ Independent a p ∧
      Origin.applyAction (action p) none (.create (promise p)) =
        some (.established (promise p)) ∧
      Owes (promise p) d.against d.byWhom d.conduct d.object d.quantity

theorem entitlement (a d) : d ∈ (before a).demands ↔ Entitled a d := by
  rw [claims,Entitled]
  simp only [←demand_iff,exact_request]
  apply or_congr eq_comm
  exact ⟨fun ⟨p,c,i,g⟩ => ⟨p,c,i,created a p i,g⟩,fun ⟨p,c,i,_,g⟩ => ⟨p,c,i,g⟩⟩

structure Description (m : Measure) (a : Ledger) (s : Context)
    (f : File) (r : Option Reply) (z : Report) : Prop where
  offer : z.proposal = f.t.frame.proposal
  response : z.response = r
  count : a.principal.units + z.excessOffered = z.proposal.what.units
  book : BookLaw a r z.package z.book
  claims : ∀ d, d ∈ z.book.demands ↔ Entitled a d
  letters : ∀ e, e ∈ z.book.learned ↔ Informed a e
  whole : PackageLaw m a f.t z.package
  access : z.canSeparateOrExact = true ↔ Offered f.t s
  extent : z.rejectedDue = true ↔ Covered f.t s r
  take : AmountLaw a.principal.units z.toAccept (Offered f.t s ∧ Clear f.t)
  mora : AmountLaw a.principal.units z.inDelay (Delay f s r)
  complete : ScopeLaw m f.t s r z.refusalAllowed

variable {a : Ledger} {o : Option File} {f : File} {r : Option Reply} {s : Context}

theorem book_iff (k : Valid a) (r w b) : record a r w = b ↔ BookLaw a r w b := by
  cases b
  simp only [record,before,BookLaw,Verification.stillOwed,settle,Nat.min_zero,
    Nat.sub_zero,Nat.zero_sub,Nat.ne_of_gt k.2.2.2.1,if_false,Outcome.mk.injEq]
  simp only [eq_comm]

theorem package_iff (k : Ready a f) (m w) : whole m f.t = w ↔ PackageLaw m a f.t w := by
  constructor
  · rintro rfl; exact bounds k m
  intro g
  have b := bounds k m
  cases w with
  | required => exact b.1.mpr (g.1.mp rfl)
  | mayRefuse => exact b.2.1.mpr (g.2.1.mp rfl)
  | unresolved => exact b.2.2.mpr (g.2.2.mp rfl)

theorem scope_iff (k : Ready a f) (v m s r g) :
    overall v m f.t s r = g ↔ ScopeLaw m f.t s r g := by
  cases r with
  | none => exact eq_comm
  | some x =>
    have b := overall_iff k v m s x
    constructor
    · rintro rfl; exact b
    intro e
    cases g with
    | none => exact b.2.2.mpr (e.2.2.mp rfl)
    | some y =>
      cases y with
      | true => exact b.2.1.mpr (e.2.1.mp rfl)
      | false => exact b.1.mpr (e.1.mp rfl)

theorem amount_iff {n : Nat} {b : Bool} {p : Prop} (pos : 0 < n) (e : b = true ↔ p) (x) :
    (if b then n else 0) = x ↔ AmountLaw n x p := by
  rw [AmountLaw,←e]
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true,iff_false,iff_true] <;> omega

theorem report_iff (h : History a o f r) (l : Located f.t s) (v m z) :
    report v m a s f r = z ↔ Description m a s f r z := by
  have k := h.2.1
  have pos := k.valid.2.2.2.1
  have n := k.size
  rw [k.link.1] at n
  have extent : r.any (includes f.t s) = true ↔ Covered f.t s r := by
    cases r <;> simp [Covered,Option.any,includes_iff]
  have t := amount_iff pos (duty_iff k v s)
  have d := amount_iff pos (late_iff h l v)
  constructor
  · rintro rfl
    refine ⟨rfl,rfl,?_,(book_iff k.valid ..).mp rfl,entitlement a,knowledge a,bounds k m,
      accessible_iff ..,extent,(t _).mp ?_,(d _).mp ?_,(scope_iff k v m s r _).mp rfl⟩
    · simp only [report,k.link.1]; omega
    · simp only [report,k.link.1]
    · simp only [report,k.link.1]
  · intro y
    have w := (package_iff k m _).mpr y.whole
    have b := (book_iff k.valid ..).mpr y.book
    rw [← w] at b
    have u : accessible f.t s = z.canSeparateOrExact :=
      Bool.eq_iff_iff.mpr ((accessible_iff ..).trans y.access.symm)
    have j : r.any (includes f.t s) = z.rejectedDue :=
      Bool.eq_iff_iff.mpr (extent.trans y.extent.symm)
    have p := (t _).mpr y.take
    have q := (d _).mpr y.mora
    have g := (scope_iff k v m s r _).mpr y.complete
    have c : f.t.frame.proposal.what.units - a.principal.units = z.excessOffered := by
      rw [← y.offer,← y.count]; omega
    simp only [report,k.link.1,b,c,p,q,g,u,j]
    rw [w,← y.offer,← y.response]

def Path (a : Ledger) (o : Option File) (s : Context) (f : File) (r : Option Reply) :=
  History a o f r ∧ Located f.t s ∧ Dated s r

def Answer (m : Measure) (a : Ledger) (o : Option File) (s : Context) (z : Report) :=
  ∃ f r, Path a o s f r ∧ Description m a s f r z



theorem run_iff (v m a o s z) : run v m a o s = some z ↔ Answer m a o s z := by
  constructor
  · cases e : scan a o with
    | none => simp [run,e]
    | some y =>
      obtain ⟨g,x⟩ := y
      have h := (scan_iff ..).mp e
      simp only [run,e,bind,Option.some_bind]
      split
      · next ok =>
        simp only [Bool.and_eq_true,located_iff,dated_iff] at ok
        exact fun p => ⟨g,x,⟨h,ok⟩,(report_iff h ok.1 v m z).mp (Option.some.inj p)⟩
      · simp
  rintro ⟨g,x,⟨h,l,b⟩,k⟩
  simp [run,(scan_iff ..).mpr h,(located_iff ..).mpr l,(dated_iff ..).mpr b,
    (report_iff h l v m z).mpr k]

theorem fromFacts (h : Path a o s f r) (v m) :
    ∃ z, run v m a o s = some z ∧ read v m a o = some z.book ∧
      Description m a s f r z ∧ (∀ d, d ∈ z.book.demands ↔
        d = a.principal.answer ∨
          ∃ p, a.contract = some p ∧ Independent a p ∧ (promise p).answer = d) := by
  have y := (report_iff h.1 h.2.1 v m _).mp rfl
  exact ⟨_,(run_iff ..).mpr ⟨f,r,h,y⟩,fromHistory h.1 v m,y,claims a⟩

theorem onPath (h : Path a o s f r) (v m z) :
    run v m a o s = some z ↔ Description m a s f r z := by
  obtain ⟨w,ok,_,d,_⟩ := fromFacts h v m
  rw [ok,Option.some.injEq,←report_iff h.1 h.2.1 v m,(report_iff h.1 h.2.1 v m w).mpr d]

theorem projected {v m z} (ok : run v m a o s = some z) : read v m a o = some z.book := by
  obtain ⟨g,x,h,d⟩ := (run_iff ..).mp ok
  rw [← (report_iff h.1 h.2.1 v m _).mpr d]
  exact fromHistory h.1 v m

theorem delay_bound {v m z} (ok : run v m a o s = some z) (n : 0 < z.inDelay) :
    z.inDelay = a.principal.units ∧ z.toAccept = z.inDelay ∧ z.rejectedDue = true ∧
    z.refusalAllowed = some false ∧ z.inDelay + z.excessOffered = z.proposal.what.units := by
  obtain ⟨g,x,h,d⟩ := (run_iff ..).mp ok
  have e := d.mora.2.resolve_left (Nat.ne_of_gt n)
  obtain ⟨c,k,_⟩ := d.mora.1.mp e
  rw [e]
  refine ⟨rfl,?_,d.extent.mpr c,?_,d.count⟩
  · obtain ⟨_,_,u⟩ := c
    exact d.take.1.mpr ⟨u.1,k⟩
  · obtain ⟨_,rfl,u⟩ := c
    exact d.complete.1.mpr ⟨u,k⟩


namespace Money
open Revision




def matchesInput (f : File) (start : Moment) (q : Integrated.Request) :=
  let h := (principalInput q.input.story).raw
  let b := f.t.frame.principal
  let x := f.t.frame.proposal
  FullThird.linked (exactTender f.t).frame h.terms && b.deal == h.terms.debt &&
    b.source != x.uid && start.earlier x.time && f.cut.day == h.asOf &&
    (Life.visible h).filter Cash.monetary == Cash.tape f.t start none

def SameInput (f : File) (start : Moment) (q : Integrated.Request) :=
  let h := (principalInput q.input.story).raw
  let b := f.t.frame.principal
  let x := f.t.frame.proposal
  (∃ k, b.object = .money k) ∧ b.key = h.terms.debt ∧ b.debtor = h.terms.original ∧
    b.creditor = h.terms.creditor ∧ b.units = h.terms.principal ∧ b.deal = h.terms.debt ∧
    b.source ≠ x.uid ∧ start.earlier x.time = true ∧ f.cut.day = h.asOf ∧
    (Life.visible h).filter Cash.monetary = [⟨b.source,b.key,start.day,start.pos,.opened⟩]

theorem matches_iff (k : Ready a f) (start q) :
    matchesInput f start q = true ↔ SameInput f start q := by
  have u : Outsider (exactTender f.t).frame := k.outsider
  have e : Same (exactTender f.t).frame := ⟨(exact_ready k).subject,Nat.le_refl _⟩
  simp only [matchesInput,SameInput,Bool.and_eq_true,FullThird.linked_iff,FullThird.Linked,
    u,e,true_and,bne_iff_ne,beq_iff_eq,and_assoc]
  rfl

def compare (v : Reading) (m : Measure) (a : Ledger) (o : Option File) (s : Context)
    (start : Moment) (q : Integrated.Request) (p : Integrated.Policy) :=
  (Integrated.evaluate q p,
    (run v m a o s).bind fun z =>
      (active a o).bind fun g => if matchesInput g start q then some z else none)

theorem compare_iff (v m a o s start q p z) :
    (compare v m a o s start q p).2 = some z ↔
      ∃ f r, Path a o s f r ∧ SameInput f start q ∧ Description m a s f r z := by
  constructor
  · cases e : run v m a o s with
    | none => simp [compare,e]
    | some w =>
      obtain ⟨g,x,h,d⟩ := (run_iff ..).mp e
      simp only [compare,e,Option.some_bind,h.1.1]
      split
      · next test =>
        rintro y
        cases Option.some.inj y
        exact ⟨g,x,h,(matches_iff h.1.2.1 ..).mp test,d⟩
      · simp
  rintro ⟨g,x,h,k,d⟩
  have e := (onPath h v m z).mpr d
  simp [compare,e,h.1.1,(matches_iff h.1.2.1 ..).mpr k]



theorem totals {v m start q p z}
    (ok : (compare v m a o s start q p).2 = some z) :
    Amount.Bridge.predict q.input = (0,0,a.principal.units,0,0) ∧
    (∃ g, z.book.receipt = some (g,⟨0,a.principal.units,0⟩) ∧
      g.due = some a.principal.answer) ∧
    ∀ w, (compare v m a o s start q p).1 = .ok w →
      Amount.Bridge.totals w.answer.principal.book = (0,0,a.principal.units,0,0) := by
  obtain ⟨g,x,h,k,d⟩ := (compare_iff ..).mp ok
  obtain ⟨_,_,_,_,n,_,_,_,_,es⟩ := k
  have ar : Amount.Bridge.predict q.input = (0,0,a.principal.units,0,0) := by
    unfold Amount.Bridge.predict
    dsimp only
    rw [Cash.unchanged,es,←n]
    simp [Compare.B.sums,Compare.B.effect,h.1.2.1.link.1]
  exact ⟨ar,⟨_,d.book.2.2.2,rfl⟩,fun w e => (Amount.Bridge.aggregate q p w e).trans ar⟩

end Money
end Dogma.Foreign.PartialDefence.Before.ExtraOffer

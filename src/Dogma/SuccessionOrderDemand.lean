import Dogma.SuccessionOrderEnd
import Dogma.MeansCourse
import Dogma.SuretyRoute






set_option autoImplicit false
namespace Dogma.SuccessionOrder
open Personal Personal.Promise ContinuationThing Secondary.Means
open Obligations.Surety (Route)

structure Paper where
  asset : Object
  dialog : Secondary.History
  ways : Option Snapshot
  deriving Repr, DecidableEq


def potential (h : History) (v : Valuation) :=
  (retained h).map fun z => request h z v

theorem potential_iff (h v a) : potential h v = some a ↔
    ∃ z, Meaning h (.live z) ∧ Answer h z v a := by
  rw [potential,Option.map_eq_some']
  simp only [retained_iff]
  exact exists_congr fun z => and_congr_right fun hz => amount_iff hz.1 hz.2 v a

theorem oldClaim (h v) (s : h.deed.route = .solidary) : potential h v = claim h v := by
  rw [potential,claim,oldRetained h s]



def mainDebt (h : History) (z : Account) (v : Valuation) : Bond :=
  match h.form with
  | .ordinary => {z.current with object := .money h.i.data.currency, units := v.unpaidLoss.getD 0}
  | .material _ => z.current

def relation (h : History) (z : Account) (v : Valuation) (s : Suit) : Secondary.Relation :=
  ⟨mainDebt h z v,s.p,s.qty,z.party.since,.security true,true⟩

def seen (h : History) (p : Paper) := Instant.visibleHistory p.dialog h.cut

def unspentId (h : History) (k : Key) :=
  k != h.i.file.payment.paid.delivery.uid &&
  (h.xs.prior ++ h.xs.later).all fun x => x.uid != k

def Fresh (h : History) (k : Key) :=
  k ≠ h.i.file.payment.paid.delivery.uid ∧ ∀ x ∈ h.xs.prior ++ h.xs.later, x.uid ≠ k



def aligned (h : History) (z : Account) (v : Valuation) (s : Suit) (p : Paper) :=
  let q := seen h p
  p.asset == (mainDebt h z v).object && z.party.since.through q.request.time &&
  h.i.data.defaultAt.any (·.through q.request.time) &&
  h.xs.later.all (fun x => x.time.earlier q.request.time) &&
  unspentId h q.request.uid && q.answer.all (fun x => unspentId h x.uid) &&
  Secondary.applies .citation (relation h z v s) h.i.file.payment.primary.terms.due h.cut q

def Prior (h : History) (z : Account) (v : Valuation) (s : Suit) (p : Paper) :=
  let q := seen h p
  p.asset = (mainDebt h z v).object ∧ z.party.since.through q.request.time = true ∧
  (∃ d, h.i.data.defaultAt = some d ∧ d.through q.request.time = true) ∧
  (∀ x ∈ h.xs.later, x.time.earlier q.request.time = true) ∧ Fresh h q.request.uid ∧
  (∀ x, q.answer = some x → Fresh h x.uid) ∧
  Secondary.Established .citation (relation h z v s) h.cut ∧
  Secondary.addressed (relation h z v s) h.i.file.payment.primary.terms.due h.cut q.request = true ∧
  ∀ e, q.answer = some e → Secondary.valid q.request e = true

theorem aligned_iff (h z v s p) : aligned h z v s p = true ↔ Prior h z v s p := by
  have all (f : Secondary.Answer → Bool) :
      (seen h p).answer.all f = true ↔ ∀ e, (seen h p).answer = some e → f e = true := by
    cases (seen h p).answer <;> simp [Option.all]
  have breach : h.i.data.defaultAt.any (·.through (seen h p).request.time) = true ↔
      ∃ d, h.i.data.defaultAt = some d ∧ d.through (seen h p).request.time = true := by
    cases h.i.data.defaultAt <;> simp [Option.any]
  simp only [aligned,Prior,Secondary.applies,Bool.and_eq_true,beq_iff_eq,unspentId,Fresh,
    bne_iff_ne,List.all_eq_true,Secondary.source_iff,breach,all,and_assoc]

theorem addressee {h z v s p} (a : Prior h z v s p) :
    p.dialog.request.what.debtor = z.party.now ∧
    p.dialog.request.what.creditor = z.original.creditor ∧
    p.dialog.request.what.key = z.original.key ∧
    p.dialog.request.deal = z.original.deal ∧
    z.party.since.through p.dialog.request.time = true ∧
    p.dialog.request.time.earlier h.cut = true := by
  obtain ⟨_,since,_,_,_,_,_,ok,_⟩ := a
  obtain ⟨deal,key,cred,deb,_,_,_,cut,_⟩ := (Secondary.addressed_iff ..).mp ok
  have face : (relation h z v s).debt.debtor = z.party.now ∧
      (relation h z v s).debt.creditor = z.original.creditor ∧
      (relation h z v s).debt.key = z.original.key ∧
      (relation h z v s).debt.deal = z.original.deal := by
    cases k : h.form <;> simp [relation,mainDebt,k,ContinuationThing.Result.current]
  exact ⟨deb.symm.trans face.1,cred.symm.trans face.2.1,key.trans face.2.2.1,
    deal.trans face.2.2.2,since,cut⟩

def first (h : History) (p : Paper) := Secondary.schedule .receipt (seen h p) h.cut



def Trigger (h : History) (p : Paper) (n : Nat) :=
  let q := seen h p
  (∃ last, q.request.what.deadline = some last ∧ last.earlier h.cut = true ∧
    ¬ ∃ e u, q.answer = some e ∧ e.what.received = some u ∧ u.through last = true) ∨
  (∃ e d, q.answer = some e ∧ e.what.received = some d ∧ d.earlier h.cut = true ∧
    n ≤ e.what.refused)

theorem first_iff (h p n) (pos : 0 < n) (le : n ≤ p.dialog.request.what.amount) :
    n ≤ first h p ↔ Trigger h p n := by
  exact Secondary.schedule_iff .receipt (seen h p) h.cut n le pos



def waysOK (h : History) (z : Account) (v : Valuation) (p : Paper) (b : Snapshot) :=
  Secondary.Means.current p.dialog.request.uid (mainDebt h z v).units 0 h.cut b &&
    (h.form == .ordinary || b.amounts.direct == 0)

def Ways (h : History) (z : Account) (v : Valuation) (p : Paper) (b : Snapshot) :=
  b.requestId = p.dialog.request.uid ∧ b.asOf = h.cut ∧ b.balance = (mainDebt h z v).units ∧
  b.amounts.shared ≤ b.amounts.setoff ∧ b.amounts.shared ≤ b.amounts.direct ∧
  (h.form = .ordinary ∨ b.amounts.direct = 0)

theorem ways_iff (h z v p b) : waysOK h z v p b = true ↔ Ways h z v p b := by
  simp [waysOK,Ways,Secondary.Means.current,admissible,and_assoc]



def step (h : History) (z : Account) (v : Valuation) (s : Suit)
    (p : Paper) (w : Routes.Check) (n : Nat) :=
  aligned h z v s p && decide (n ≤ p.dialog.request.what.amount) &&
  decide (n ≤ first h p) &&
  match w with
  | .firstOnly => true
  | .together r => p.ways.any fun b =>
      waysOK h z v p b && decide (n ≤ access r (first h p) (union b.amounts))

def Direct (h : History) (z : Account) (v : Valuation) (p : Paper) (n : Nat) :
    Routes.Check → Prop
  | .firstOnly => True
  | .together r => ∃ b, p.ways = some b ∧ Ways h z v p b ∧
      ((r = .uncovered ∧ n + union b.amounts ≤ first h p) ∨
       (r = .exhaust ∧ union b.amounts = 0) ∨
       (r = .complete ∧ union b.amounts < first h p))

theorem step_iff (h z v s p w n) (pos : 0 < n) :
    step h z v s p w n = true ↔ Prior h z v s p ∧ n ≤ p.dialog.request.what.amount ∧
      Trigger h p n ∧ Direct h z v p n w := by
  have ways (r : Reading) :
      (p.ways.any fun b =>
        waysOK h z v p b && decide (n ≤ access r (first h p) (union b.amounts))) = true ↔
      n ≤ first h p ∧ Direct h z v p n (.together r) := by
    unfold Direct
    cases p.ways <;> simp [Option.any,ways_iff,size _ _ _ _ pos,and_assoc,and_left_comm,and_comm]
  simp only [step,Bool.and_eq_true,decide_eq_true_eq,aligned_iff,and_assoc]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro le
  cases w <;> simp [ways,first_iff h p n pos le,Direct]

def gate (h : History) (z : Account) (v : Valuation) (s : Suit)
    (paper : Option Paper) (w : Routes.Check) (n : Nat) :=
  match h.deed.route with
  | .solidary => true
  | .subsidiary => paper.any fun p => step h z v s p w n
  | .agreedOrder => false

def Order (h : History) (z : Account) (v : Valuation) (s : Suit)
    (paper : Option Paper) (w : Routes.Check) (n : Nat) :=
  h.deed.route = .solidary ∨
  (h.deed.route = .subsidiary ∧ ∃ p, paper = some p ∧ Prior h z v s p ∧
    n ≤ p.dialog.request.what.amount ∧ Trigger h p n ∧ Direct h z v p n w)

theorem gate_iff (h z v s paper w n) (pos : 0 < n) :
    gate h z v s paper w n = true ↔ Order h z v s paper w n := by
  cases r : h.deed.route <;> cases paper <;> simp [gate,Order,r,Option.any,step_iff _ _ _ _ _ _ _ pos]

def present (h : History) (v : Valuation) (paper : Option Paper)
    (w : Routes.Check) (n : Nat) : Option Suit := do
  let z ← retained h
  let .known (some s) := request h z v | none
  if decide (0 < n ∧ n ≤ s.qty) && gate h z v s paper w n
  then some {s with qty := n} else none

def Permissible (h : History) (v : Valuation) (paper : Option Paper)
    (w : Routes.Check) (n : Nat) (u : Suit) :=
  ∃ z, Meaning h (.live z) ∧ ∃ s, ContinuationThing.Demand h z v s ∧ 0 < n ∧ n ≤ s.qty ∧
    Order h z v s paper w n ∧ u = {s with qty := n}

theorem present_iff (h v paper w n u) :
    present h v paper w n = some u ↔ Permissible h v paper w n u := by
  simp only [Permissible,present,bind,Option.bind_eq_some,←retained_iff]
  apply exists_congr
  intro z
  apply and_congr_right
  intro hz
  have k := (retained_iff ..).mp hz
  have due (s) : ContinuationThing.Demand h z v s ↔ request h z v = .known (some s) :=
    (amount_iff k.1 k.2 v (.known (some s))).symm
  cases r : request h z v with
  | unknown => simp [due,r]
  | known a =>
    cases a with
    | none => simp [due,r]
    | some s =>
      by_cases pos : 0 < n
      · simp [due,r,pos,gate_iff _ _ _ _ _ _ _ pos,eq_comm (a:=u),and_assoc]
      · simp [due,r,pos]


theorem samePotential (h r v) : potential (withRoute h r) v = potential h v := by
  have a : retained (withRoute h r) = retained h := by rw [retained,retained,sameBalance]
  have e (z) : request (withRoute h r) z v = request h z v := by
    cases m : h.form <;> simp only [request,withRoute,m] <;> rfl
  simp only [potential,a,e]

theorem liveRequired {h v paper w n u} (a : present h v paper w n = some u) :
    ∃ z, status h = some (h.deed.route,.live z) ∧ Due h ∧
      u.k = z.original.creditor ∧ u.p = z.surety ∧ u.instrument = z.instrument ∧
      u.principal = z.original.key ∧ u.qty = n ∧ 0 < n ∧
      (z.kind = .ordinary → ∃ m, v.unpaidLoss = some m ∧ n ≤ h.sum m ∧
        u.asset = .money h.i.data.currency) ∧
      (z.kind = .inKind → n ≤ z.left ∧ u.asset = z.current.object) := by
  obtain ⟨z,live,s,⟨due,d⟩,pos,le,_,rfl⟩ := (present_iff ..).mp a
  refine ⟨z,(status_iff ..).mpr ⟨rfl,live⟩,due,?_⟩
  obtain ⟨⟨_,_,orig,id,who,kind,_⟩,_⟩ := live
  rw [ContinuationThing.Result.current,orig,id,who,kind]
  cases e : h.form with
  | ordinary =>
    rw [e] at d
    obtain ⟨m,loss,_,rfl⟩ := d
    exact ⟨rfl,rfl,rfl,rfl,rfl,pos,fun _ => ⟨m,loss,le,rfl⟩,by intro k; contradiction⟩
  | material clause =>
    rw [e] at d
    change s = h.suit h.original.object z.left at d
    subst s
    exact ⟨rfl,rfl,rfl,rfl,rfl,pos,by intro k; contradiction,fun _ => ⟨le,rfl⟩⟩

theorem noLive (h : History) (a : ¬ ∃ z, finding h = some (.live z)) (v paper w n) :
    present h v paper w n = none := by
  cases eq : present h v paper w n with
  | none => rfl
  | some u =>
    obtain ⟨z,f,_⟩ := liveRequired eq
    exact (a ⟨z,(finding_iff ..).mpr ((status_iff ..).mp f).2⟩).elim

theorem mustAsk {h v paper w n u} (sub : h.deed.route = .subsidiary)
    (a : present h v paper w n = some u) :
    ∃ z p, finding h = some (.live z) ∧ paper = some p ∧
      p.dialog.request.what.debtor = z.party.now ∧
      p.dialog.request.what.key = z.original.key ∧
      p.dialog.request.time.earlier h.cut = true ∧ Trigger h p n ∧ Direct h z v p n w := by
  obtain ⟨z,live,_,_,_,_,order,_⟩ := (present_iff ..).mp a
  rcases order with s | ⟨_,p,b,f,_,tr,d⟩
  · rw [sub] at s; contradiction
  obtain ⟨deb,_,key,_,_,t⟩ := addressee f
  exact ⟨z,p,(finding_iff ..).mpr live,b,deb,key,t,tr,d⟩

theorem noPrior {h : History} (sub : h.deed.route = .subsidiary) (v w n) :
    present h v none w n = none := by
  cases e : present h v none w n with
  | none => rfl
  | some u =>
    obtain ⟨_,_,_,bad,_⟩ := mustAsk sub e
    contradiction

theorem fullBarrier {h v p n u r} (sub : h.deed.route = .subsidiary)
    (a : present h v (some p) (.together r) n = some u) :
    ∃ b, p.ways = some b ∧ b.amounts.setoff < first h p ∧ b.amounts.direct < first h p := by
  obtain ⟨_,_,_,_,pos,_,o,_⟩ := (present_iff ..).mp a
  obtain ⟨_,q,_,e,_,_,_,_,d⟩ := mustAsk sub a
  cases Option.some.inj e
  obtain ⟨b,ways,info,choice⟩ := d
  obtain ⟨_,_,_,x,y,_⟩ := info
  have bound : n ≤ first h p := by
    rcases o with bad|⟨_,paper,same,_,limit,t,_⟩
    · rw [sub] at bad; contradiction
    cases Option.some.inj same
    exact (first_iff h p n pos limit).mpr t
  refine ⟨b,ways,?_⟩
  simp only [union] at choice
  omega




structure Report where
  route : Route
  position : Option Finding
  own : Option Natural.Amount
  firstOnly : Option Suit
  together : Option Suit
  deriving DecidableEq

def evaluate (h : History) (v : Valuation) (p : Option Paper) (r : Reading) (n : Nat) : Report :=
  ⟨h.deed.route,finding h,potential h v,present h v p .firstOnly n,
   present h v p (.together r) n⟩

def Describes (h : History) (v : Valuation) (p : Option Paper) (r : Reading)
    (n : Nat) (b : Report) : Prop :=
  b.route = h.deed.route ∧
  (∀ f, b.position = some f ↔ Meaning h f) ∧
  (∀ a, b.own = some a ↔ ∃ z, Meaning h (.live z) ∧ Answer h z v a) ∧
  (∀ u, b.firstOnly = some u ↔ Permissible h v p .firstOnly n u) ∧
  (∀ u, b.together = some u ↔ Permissible h v p (.together r) n u)

private theorem byValues {α : Type} {x y : Option α}
    (a : ∀ u, x = some u ↔ y = some u) : x = y := by
  cases x with
  | some u => exact ((a u).mp rfl).symm
  | none =>
    cases y with
    | none => rfl
    | some u => exact (a u).mpr rfl

theorem evaluate_iff (h v p r n b) : evaluate h v p r n = b ↔ Describes h v p r n b := by
  constructor
  · rintro rfl
    exact ⟨rfl,finding_iff h,potential_iff h v,present_iff h v p .firstOnly n,
      present_iff h v p (.together r) n⟩
  · obtain ⟨mode,pos,own,one,both⟩ := b
    simp only [Describes,←potential_iff,←present_iff]
    simp only [←finding_iff]
    rintro ⟨rfl,f,a,g,k⟩
    rw [byValues f,byValues a,byValues g,byValues k]
    rfl

end Dogma.SuccessionOrder

import Dogma.InsideShareIdentity



set_option autoImplicit false
namespace Dogma.Plural.InsideShare.Panel.Stage
open External External.Schedule ShareBack Contract
open External.Schedule.Expense (Request duty names othersDue)

structure Consent where
  signed : Voice
  amount : Nat
  deriving DecidableEq

def voices (xs : List Consent) := xs.map Consent.signed

def bound (r : Request) (e : Edition) (n : Nat) (v : Consent) :=
  v.signed.yes && v.signed.text==e && decide (v.signed.who ∈ names r) &&
    v.signed.stamp.through e.deed.startAt && v.amount != n

def gate (r : Request) (xs : List Consent) (e : Edition) (n : Nat) :=
  r.signatures.isEmpty && !clash r (voices xs) && accepted r (voices xs) e &&
    !(xs.any (bound r e n)) && first r && decide (0<n ∧ n<(duty r).face)

def Admitted (r : Request) (xs : List Consent) (e : Edition) (n : Nat) :=
  r.signatures=[] ∧ Consistent r (voices xs) ∧ Current r (material r (voices xs)) e ∧
    (∀ v ∈ xs, v.signed.yes=true → v.signed.text=e → v.signed.who ∈ names r →
      v.signed.stamp.through e.deed.startAt=true → v.amount=n) ∧
    Initial r ∧ 0<n ∧ n<(duty r).face

theorem gate_iff (r xs e n) : gate r xs e n=true ↔ Admitted r xs e n := by
  have h : (!xs.any (bound r e n))=true ↔
      ∀ v ∈ xs, v.signed.yes=true → v.signed.text=e → v.signed.who ∈ names r →
        v.signed.stamp.through e.deed.startAt=true → v.amount=n := by
    simp [←Bool.not_eq_true,List.any_eq_true,bound,and_imp]
  have k : r.signatures.isEmpty=true ↔ r.signatures=[] := by cases r.signatures <;> simp [List.isEmpty]
  simp only [gate,Bool.and_eq_true,h,k,Bool.not_eq_true',consistent_iff,accepted_iff,
    first_iff,decide_eq_true_eq,Admitted,and_assoc]

def stage (r : Request) (xs : List Consent) (e : Edition) (n : Nat) : Option Sheet := do
  if !(gate r xs e n) then none else
    let (j,k) ← seats (othersDue r)
    let d ← prices r.payer j k e.deed.terms
    let l ← Payout.ledger r
    let x ← Schedule.read r.x (fun z => some (contributions r j k z))
    if n+l.unpaid=(duty r).face then
      let a ← remit n e.shared x d
      return ⟨j,k,x,d,a⟩
    else none

structure Scheduled (r : Request) (xs : List Consent) (e : Edition) (n : Nat) (s : Sheet) : Prop where
  valid : Admitted r xs e n
  places : othersDue r=[s.second,s.third]
  assigned : ∃ a, e.deed.terms=.price a ∧ Named.Same [r.payer,s.second,s.third] a
    (rows r.payer s.second s.third s.shares)
  certified : Payout.Scope r ∧ ∃ l : Payout.Ledger, n+l.unpaid=(duty r).face ∧
    ∀ z, World r.x z → Payout.snapshot r z=l ∧ contributions r s.second s.third z=s.paid
  firstPaid : 0<s.paid.a
  group : e.shared=true ↔ 0<s.paid.b+s.paid.c
  sum : s.shares.total=n
  accounts : Direct s.paid s.shares s.pay

theorem stage_iff (r xs e n s) : stage r xs e n=some s ↔ Scheduled r xs e n s := by
  have branch (a : Prop) [Decidable a] (y : Option Sheet) :
      (if a then y else none)=some s ↔ a ∧ y=some s := by split <;> simp_all
  have start : stage r xs e n=some s ↔ Admitted r xs e n ∧
      (do
        let (j,k) ← seats (othersDue r)
        let d ← prices r.payer j k e.deed.terms
        let l ← Payout.ledger r
        let x ← Schedule.read r.x (fun z => some (contributions r j k z))
        if n+l.unpaid=(duty r).face then
          let a ← remit n e.shared x d
          return Sheet.mk j k x d a
        else none)=some s := by
    rw [←gate_iff];cases q : gate r xs e n <;> simp [stage,q]
  rw [start]
  simp only [bind,Option.bind_eq_some,branch,pure,Option.some.injEq]
  constructor
  · rintro ⟨a,⟨j,k⟩,names,d,pr,l,ll,x,xc,h,z,g,rfl⟩
    obtain ⟨p,c,m,b⟩ := (remit_iff ..).mp g
    obtain ⟨ok,q⟩ := (Payout.ledger_iff ..).mp ll
    have u := ((Schedule.exactly ..).mp xc).2
    exact ⟨a,(seats_iff ..).mp names,(prices_iff ..).mp pr,
      ⟨ok,l,h,fun w y => ⟨q w y,Option.some.inj (u w y)⟩⟩,p,c,m,b⟩
  intro b
  obtain ⟨ok,l,h,q⟩ := b.certified
  exact ⟨b.valid,⟨s.second,s.third⟩,(seats_iff ..).mpr b.places,_,(prices_iff ..).mpr b.assigned,
    l,(Payout.ledger_iff ..).mpr ⟨ok,fun w y => (q w y).1⟩,s.paid,
    (Schedule.exactly ..).mpr ⟨ok.valid,fun w y => congrArg some (q w y).2⟩,
    h,_,(remit_iff ..).mpr ⟨b.firstPaid,b.group,b.sum,b.accounts⟩,rfl⟩

theorem stillOpen {r xs e n s} (g : stage r xs e n=some s) :
    (∃ l, Payout.ledger r=some l ∧ 0<l.unpaid ∧ n+l.unpaid=(duty r).face) ∧
    s.paid.total=n ∧ s.pay.gives.total=s.pay.gets.total ∧ s.pay.gets.total≤n := by
  have b := (stage_iff ..).mp g
  obtain ⟨v,l,u,q⟩ := b.certified
  have m := b.valid.2.2.2.2.2.2
  have d := (moves_iff ..).mpr b.accounts
  have z := d.1.trans b.sum
  have a := conserved b.accounts
  exact ⟨⟨l,(Payout.ledger_iff ..).mpr ⟨v,fun w y => (q w y).1⟩,by omega,u⟩,
    z,a.1,z ▸ a.2.1⟩
theorem everyone {r xs e n s} (g : stage r xs e n=some s) :
    ∀ p∈names r, ∃ v∈xs, v.signed.who=p ∧ v.signed.yes=true ∧ v.signed.text=e ∧
      v.signed.stamp.through e.deed.startAt=true ∧ v.amount=n := by
  intro p m
  have h := ((stage_iff ..).mp g).valid
  have a := h.2.2.1
  have d : p ∈ e.deed.duty.group.payers.ids := by rw [a.identity];exact m
  obtain ⟨v,mem,w,t,u⟩ := a.active.2.2.2.1 p d
  have k := (recorded ..).mp mem
  have z : v∈voices xs := k.1.resolve_right (by simp [h.1])
  obtain ⟨p',m',rfl⟩ := List.mem_map.mp z
  exact ⟨p',m',w,k.2.1,t,u,h.2.2.2.1 p' m' k.2.1 t k.2.2 u⟩
end Dogma.Plural.InsideShare.Panel.Stage

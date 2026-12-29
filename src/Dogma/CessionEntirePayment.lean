import Dogma.CessionPostingTests



set_option autoImplicit false
namespace Dogma.Cession.Bank.Whole

inductive Reach where | retained | assigned | eitherPart | timingOpen
  deriving DecidableEq, Repr



structure Rooms where
  old : Nat
  fresh : Nat
  deriving Repr, DecidableEq

def rooms (v : Reach) (a b : Nat) :=
  match v with
  | .retained => some (Rooms.mk a 0)
  | .assigned => some (Rooms.mk 0 b)
  | .eitherPart => some (Rooms.mk a b)
  | .timingOpen => none

structure Range where
  effective : Nat
  lowOld : Nat
  highOld : Nat
  unapplied : Nat
  deriving Repr, DecidableEq

def range (r : Rooms) (n : Nat) :=
  let k := min n (r.old+r.fresh)
  Range.mk k (k-r.fresh) (min k r.old) (n-k)

def represents (z : Range) (u v : Nat) :=
  z.lowOld≤u ∧ u≤z.highOld ∧ u+v=z.effective

def admissible (r : Rooms) (n u v : Nat) :=
  u≤r.old ∧ v≤r.fresh ∧ u+v≤n ∧ (u+v=n ∨ u=r.old ∧ v=r.fresh)

theorem exact (r n u v) : represents (range r n) u v ↔ admissible r n u v := by
  simp only [represents,range,admissible];omega

theorem extremes (r n) :
    let z := range r n
    represents z z.lowOld (z.effective-z.lowOld) ∧
    represents z z.highOld (z.effective-z.highOld) ∧
    z.effective+z.unapplied=n := by
  simp only [range,represents];omega

def earlier (b : Mail.Box) (t : Moment) (m : Move) :=
  b.letters.any fun x => Mail.effective b.view m t x &&
    x.reached.any (fun d => d.earlier t)

theorem earlier_iff (b t m) : earlier b t m=true ↔
    ∃ x ∈ b.letters, Mail.Effective b.view m t x ∧
      ∃ d, x.reached=some d ∧ d.earlier t=true := by
  have w (y : Option Moment) : y.any (fun d => d.earlier t)=true ↔
      ∃ d, y=some d ∧ d.earlier t=true := by cases y <;> simp [Option.any]
  simp [earlier,List.any_eq_true,Mail.effective_iff,w]

def mode (x : Placement) (p : Posting) (b : Mail.Box) :=
  if !Mail.sequenceOK b x.m p.booked then Reach.timingOpen
  else if p.number=x.current then .assigned
  else if earlier b p.booked x.m then .retained
  else if Mail.collision b p.booked [x.m] then .timingOpen else .eitherPart

theorem risk (x p b) : mode x p b=.eitherPart ↔
    Mail.sequenceOK b x.m p.booked=true ∧ p.number≠x.current ∧ ¬ Mail.seen b p.booked x.m=true := by
  have seen : Mail.seen b p.booked x.m=true ↔
      earlier b p.booked x.m=true ∨ Mail.collision b p.booked [x.m]=true := by
    simp only [Mail.notified,earlier_iff,Mail.tie_iff,List.mem_cons,List.not_mem_nil,or_false,exists_eq_left]
    constructor
    · rintro ⟨a,j,h⟩
      obtain ⟨d,k,_,u⟩ := h.2
      by_cases n : d=p.booked
      · exact .inr ⟨a,j,h,n ▸ k⟩
      apply Or.inl
      refine ⟨a,j,h,d,k,?_⟩
      simp [Moment.through,n] at u
      exact u
    · rintro (⟨a,j,h,_⟩|⟨a,j,h,_⟩) <;> exact ⟨a,j,h⟩
  rw [seen]
  unfold mode
  cases _a : Mail.sequenceOK b x.m p.booked <;> by_cases g : p.number=x.current <;>
    cases _d : earlier b p.booked x.m <;> cases _k : Mail.collision b p.booked [x.m] <;> simp [g]

theorem noTime (x p b) (h : Mail.sequenceOK b x.m p.booked=false) :
    mode x p b=.timingOpen := by simp [mode,h]



def wholePosting (x : Placement) (i : Instruction) (p : Posting) (t : Moment) :=
  i.reference==x.m && i.payer==x.m.debtor && i.id != x.m.id &&
  x.m.date.earlier i.ordered && i.ordered.through t &&
  decide (0<i.amount ∧ i.amount≤x.r.b.units) &&
  p.id != i.id && p.id != x.m.id && p.order==i.id && p.reference==x.m &&
  p.fromParty==x.m.debtor && p.unit==x.unit && p.amount==i.amount &&
  i.ordered.through p.booked && p.booked.through t && p.received

theorem sameTransfer (x i p t s) (h : place x t=some s) :
    posted x i p t=true ↔ wholePosting x i p t=true ∧ i.amount≤x.bargain.quantity := by
  obtain ⟨u,v,_⟩ := parts x t s h
  have b : i.amount≤x.bargain.quantity → i.amount≤x.r.b.units := by omega
  constructor
  · intro ok
    obtain ⟨a,c,d,e,g,h,k,w⟩ := (booked_iff ..).mp ok
    refine ⟨?_,k⟩
    simp only [wholePosting,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,and_assoc]
    exact ⟨a,c,d,e,g,h,b k,w⟩
  · rintro ⟨h,k⟩
    simp only [wholePosting,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,and_assoc] at h
    obtain ⟨a,c,d,e,g,h0,_,w⟩ := h
    exact (booked_iff ..).mpr ⟨a,c,d,e,g,h0,k,w⟩

structure Report where
  before : Share
  intended : Option Person
  recipient : Person
  waitForProof : Bool
  scope : Reach
  options : Option Range
  expense : Option Cost.Balance
  deriving Repr, DecidableEq

def calculate (x : Placement) (i : Instruction) (p : Posting) (t : Moment)
    (a : Charge) (v : Cost.Reading) (b : Mail.Box) (s : Share) (q : Person) :=
  let m := mode x p b
  let r := rooms m s.prior.b.units s.acquired.b.units
  Report.mk s (owner x i.number) q (Mail.wait b p.booked x.m) m
    (r.map fun k => range k p.amount) (costs x p a t v)

def review (x : Placement) (i : Instruction) (p : Posting) (t : Moment)
    (a : Charge) (v : Cost.Reading) (b : Mail.Box) : Option Report := do
  let s ← place x t
  if !(wholePosting x i p t) then none else
    let q ← owner x p.number
    return calculate x i p t a v b s q

theorem review_iff (x i p t a v b z) : review x i p t a v b=some z ↔
    ∃ s q, place x t=some s ∧ wholePosting x i p t=true ∧ owner x p.number=some q ∧
      z=calculate x i p t a v b s q := by
  cases h : place x t <;> cases j : wholePosting x i p t <;>
    cases k : owner x p.number <;> simp [review,h,j,k] <;> exact eq_comm

theorem conservation (x i p t a v b z r u w)
    (h : review x i p t a v b=some z) (k : z.options=some r) (g : represents r u w) :
    u≤z.before.prior.b.units ∧ w≤z.before.acquired.b.units ∧
    u+w+r.unapplied=p.amount ∧
    (z.before.prior.b.units-u)+(z.before.acquired.b.units-w)+u+w=x.r.b.units ∧
    owner x p.number=some z.recipient ∧
    (∀ y, z.expense=some y → y.move=x.m ∧ y.unit=x.unit) := by
  obtain ⟨s,q,cut,_,j,rfl⟩ := (review_iff ..).mp h
  have g0 := (parts _ _ _ cut).1
  have feeOk : ∀ y, costs x p a t v=some y → y.move=x.m ∧ y.unit=x.unit := by
    intro y ok
    have l := (Cost.review_iff ..).mp ((cost_iff ..).mp ok).2.2.2.2
    exact ⟨l.2.2.2.1,l.2.2.2.2.1⟩
  simp only [calculate] at k ⊢
  cases d : mode x p b <;> simp [d,rooms] at k
  all_goals
    subst r
    simp only [represents,range] at g ⊢
    exact ⟨by omega,by omega,by omega,by omega,j,feeOk⟩
end Dogma.Cession.Bank.Whole

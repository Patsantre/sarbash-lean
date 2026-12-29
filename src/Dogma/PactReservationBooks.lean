import Dogma.PactReservationTerms





set_option autoImplicit false
namespace Dogma.Guarantee.Revision.Pact.Reservation
open Books



def single (g : Undertaking) (f : Frame) (cut : Moment) :=
  f.paid.all fun e => !(e.time.through cut && (Books.instrument g f.currency).direct e)

theorem single_iff (g f cut) :
    single g f cut = true ↔
    ∀ e ∈ f.paid, e.time.through cut = true → ¬ Qualifies (Books.instrument g f.currency) e := by
  simp only [single,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,Bool.and_eq_true,
    direct_iff,not_and]



def fitsWire (x : History Conditions) (f : Frame) (cut t : Moment) (n : Nat) :=
  let g := x.offer.source
  f.deal == x.offer.changed.deal && f.deal != g.id && g.object == .money f.currency &&
  t.earlier f.wire.time && f.wire.time.through cut &&
  (Books.instrument g f.currency).direct f.wire && Trace.ordered (f.wire :: f.paid) && single g f cut &&
  decide (f.wire.what.units ≤ n)

def transfer (x : History Conditions) (f : Frame) (cut : Moment) : Option (Moment × Nat) :=
  match receipt x f.wire.time, x.act.change with
  | some t, .set n => if fitsWire x f cut t n then some (t,n) else none
  | _, _ => none

def Paid (x : History Conditions) (f : Frame) (cut t : Moment) (n : Nat) : Prop :=
  let g := x.offer.source
  Effective x f.wire.time t ∧ x.act.change = .set n ∧
  f.deal = x.offer.changed.deal ∧ f.deal ≠ g.id ∧ g.object = .money f.currency ∧
  t.earlier f.wire.time = true ∧ f.wire.time.through cut = true ∧
  Qualifies (Books.instrument g f.currency) f.wire ∧ Trace.Admissible (f.wire :: f.paid) ∧
  (∀ e ∈ f.paid, e.time.through cut = true → ¬ Qualifies (Books.instrument g f.currency) e) ∧
  f.wire.what.units ≤ n

theorem transfer_iff (x f cut t n) :
    transfer x f cut = some (t,n) ↔ Paid x f cut t n := by
  have h : transfer x f cut = some (t,n) ↔
      receipt x f.wire.time = some t ∧ x.act.change = .set n ∧ fitsWire x f cut t n = true := by
    unfold transfer
    cases receipt x f.wire.time <;> cases x.act.change <;> simp
    constructor
    · rintro ⟨h,rfl,rfl⟩; exact ⟨rfl,rfl,h⟩
    · rintro ⟨rfl,rfl,h⟩; exact ⟨h,rfl,rfl⟩
  rw [h]
  simp only [Paid,receipt_iff,fitsWire,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,
    direct_iff,Trace.ordered_iff,single_iff,decide_eq_true_eq,and_assoc]

def totals (x : History Conditions) (f : Frame) (cut : Moment) (i : Conditions) :=
  ledger x.offer.source f.deal f.currency f.wire.what.units cut f.paid i



def statement (x : History Conditions) (f : Frame) (cut : Moment) (v : Reach) :=
  (transfer x f cut).map fun z =>
    (settle z.2 f.wire.what.units,
     (choose x.offer z.1 f.wire.time v x.route x.docs).map (totals x f cut))

theorem statement_iff (x f cut v a u) :
    statement x f cut v = some (a,some u) ↔
      ∃ t n i, Paid x f cut t n ∧ Balances n f.wire.what.units a ∧
        Inside x t f.wire.time v i ∧ totals x f cut i = u := by
  simp only [statement,Option.map_eq_some',Prod.mk.injEq,settle_iff,choose_iff,Inside]
  constructor
  · rintro ⟨⟨t,n⟩,tr,b,i,h,eq⟩
    exact ⟨t,n,i,(transfer_iff ..).mp tr,b,h,eq⟩
  · rintro ⟨t,n,i,tr,b,h,eq⟩
    exact ⟨(t,n),(transfer_iff ..).mpr tr,b,i,h,eq⟩



theorem joint_iff (x f cut v t n a u) (p : Paid x f cut t n) :
    statement x f cut v = some (a,u) ↔
    Balances n f.wire.what.units a ∧
      ∃ i, resolve x f.wire.time v = some (.set n,t,i) ∧ i.map (totals x f cut) = u := by
  unfold statement resolve
  rw [(transfer_iff ..).mpr p,(receipt_iff ..).mpr p.1,p.2.1]
  simp [settle_iff]

theorem noTransfer_iff (x f cut v) :
    statement x f cut v = none ↔ ¬ ∃ t n, Paid x f cut t n := by
  simp only [statement,← transfer_iff]
  cases transfer x f cut with
  | none => simp
  | some z => cases z; simp


theorem movements (x f cut i u) :
    totals x f cut i = u ↔
    let g := x.offer.source
    let m := min i.ceiling f.wire.what.units
    ∃ r p q, Received (debit g f.deal f.currency 1 m) cut f.paid r ∧
      Received (debit g f.deal f.currency 2 i.fee) cut f.paid p ∧
      Received (reverse g f.deal f.currency i.back) cut f.paid q ∧
      u = ⟨f.wire.what.units,m-r,i.fee-p,i.back-q⟩ :=
  entries ..

theorem limits (x f cut v a u) (h : statement x f cut v = some (a,some u)) :
    ∃ t n i, Paid x f cut t n ∧ Inside x t f.wire.time v i ∧
      u.actual = f.wire.what.units ∧ u.actual + a.openAmount = n ∧
      a.extra = 0 ∧ u.recourse ≤ u.actual ∧ u.recourse ≤ i.ceiling ∧
      u.price ≤ i.fee ∧ u.credit ≤ i.back := by
  obtain ⟨t,n,i,p,⟨b,c,d⟩,s,y⟩ := (statement_iff ..).mp h
  have le : f.wire.what.units ≤ n := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,cap⟩ := p
    exact cap
  obtain ⟨r,l,k,_,_,_,rfl⟩ := (movements ..).mp y
  refine ⟨t,n,i,p,s,rfl,?_,?_,?_,?_,Nat.sub_le ..,Nat.sub_le ..⟩
  · dsimp; omega
  · omega
  · exact Nat.le_trans (Nat.sub_le ..) (Nat.min_le_right ..)
  · exact Nat.le_trans (Nat.sub_le ..) (Nat.min_le_left ..)



theorem excess (x f cut v a u) (h : statement x f cut v = some (a,some u))
    (over : x.offer.before.ceiling < u.recourse) :
    ∃ t n, Paid x f cut t n ∧ Own x t f.wire.time ∧
      Changed x.offer t f.wire.time x.docs ∧
      u.recourse ≤ x.offer.after.ceiling ∧ u.recourse ≤ f.wire.what.units := by
  obtain ⟨t,n,i,p,⟨_,s⟩,e,_,_,le,cap,_⟩ := limits _ _ _ _ _ _ h
  rcases s with ⟨ok,rfl⟩ | ⟨_,_,_,rfl⟩
  · exact ⟨t,n,p,ownRequired _ _ _ ok,ok,cap,e ▸ le⟩
  exact (Nat.not_lt_of_ge cap over).elim

theorem beforeTerms (x f cut v t n) (p : Paid x f cut t n)
    (full : x.docs.inventory = .complete) (cover : shield v x.route = true)
    (no : ¬ Changed x.offer t f.wire.time x.docs) :
    statement x f cut v = some (settle n f.wire.what.units,
       some (totals x f cut x.offer.before)) := by
  unfold statement
  rw [(transfer_iff ..).mpr p]
  simp [unapproved _ _ _ _ _ _ full cover no]

theorem afterTerms (x f cut v t n) (p : Paid x f cut t n)
    (clear : x.docs.inventory ≠ .conflict) (ok : Changed x.offer t f.wire.time x.docs) :
    statement x f cut v = some (settle n f.wire.what.units,
       some (totals x f cut x.offer.after)) := by
  exact (statement_iff ..).mpr ⟨t,n,_,p,(settle_iff ..).mp rfl,
    ⟨clear,Or.inl ⟨ok,rfl⟩⟩,rfl⟩




theorem excess_iff (x f cut v t n) (p : Paid x f cut t n) :
    (∃ a u, statement x f cut v = some (a,some u) ∧ x.offer.before.ceiling < u.recourse) ↔
    let r := volume (debit x.offer.source f.deal f.currency 1
        (amount x.offer.after f.wire.what.units)) cut f.paid
    x.docs.inventory ≠ .conflict ∧ Changed x.offer t f.wire.time x.docs ∧
      x.offer.before.ceiling + r < x.offer.after.ceiling ∧
      x.offer.before.ceiling + r < f.wire.what.units := by
  dsimp only
  constructor
  · rintro ⟨a,u,h,gt⟩
    obtain ⟨_,i,eq,y⟩ := (joint_iff _ _ _ _ _ _ _ _ p).mp h
    obtain ⟨i,rfl,rfl⟩ := Option.map_eq_some'.mp y
    obtain ⟨_,_,clear,alt⟩ := (result_iff ..).mp eq
    rcases alt with ⟨ok,rfl⟩ | ⟨_,_,_,rfl⟩
    · refine ⟨clear,ok,?_⟩
      simp only [totals,ledger,amount] at gt ⊢
      omega
    · simp only [totals,ledger,amount] at gt
      omega
  · rintro ⟨clear,ok,a,b⟩
    refine ⟨_,_,afterTerms _ _ _ _ _ _ p clear ok,?_⟩
    simp only [totals,ledger,amount] at a b ⊢
    omega

theorem sameDebts (x y f cut v t u m n) (p : Paid x f cut t m) (q : Paid y f cut u n)
    (fx : x.docs.inventory = .complete) (fy : y.docs.inventory = .complete)
    (cx : shield v x.route = true) (cy : shield v y.route = true)
    (nx : ¬ Changed x.offer t f.wire.time x.docs) (ny : ¬ Changed y.offer u f.wire.time y.docs)
    (g : x.offer.source = y.offer.source) (same : x.offer.before = y.offer.before) :
    (statement x f cut v).map Prod.snd = (statement y f cut v).map Prod.snd := by
  rw [beforeTerms _ _ _ _ _ _ p fx cx nx,beforeTerms _ _ _ _ _ _ q fy cy ny]
  simp [totals,g,same]

end Dogma.Guarantee.Revision.Pact.Reservation

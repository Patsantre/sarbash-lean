import Dogma.CessionStatute
set_option autoImplicit false
namespace Dogma.Cession.Policy



structure Claim where
  loss : Key
  incident : Moment
  victim : Person
  liable : Person
  insurer : Person
  covered : Key
  duty : Bond
  right : Right
  applicable : Evidence
structure Tranche where
  uid : Key
  event : Key
  receipt : Item Delivery
  known : Moment

def same (f : Claim) (x : Tranche) :=
  f.right.b.source==f.loss && f.right.b.basis==.injury && f.duty.basis==.agreement &&
    f.loss==f.covered && f.loss==x.event && f.applicable==.yes &&
    f.liable==f.right.b.debtor && f.victim==f.right.b.creditor &&
    f.insurer==f.duty.debtor && f.victim==f.duty.creditor &&
    f.duty.key != f.right.b.key && f.duty.direct x.receipt &&
    x.uid != x.receipt.uid && f.incident.through x.receipt.time

theorem facts (f x) : same f x=true ↔
    f.right.b.source=f.loss ∧ f.right.b.basis=.injury ∧ f.duty.basis=.agreement ∧
    f.loss=f.covered ∧ f.loss=x.event ∧ f.applicable=.yes ∧
    f.liable=f.right.b.debtor ∧ f.victim=f.right.b.creditor ∧
    f.insurer=f.duty.debtor ∧ f.victim=f.duty.creditor ∧
    f.duty.key≠f.right.b.key ∧ Qualifies f.duty x.receipt ∧
    x.uid≠x.receipt.uid ∧ f.incident.through x.receipt.time=true := by
  simp [same,direct_iff,and_assoc]

def reduced (f : Claim) (n : Nat) :=
  {f.right with b:={f.right.b with units:=n}}
def allocate (f : Claim) (x : Tranche) : Item Delivery :=
  {x.receipt with deal:=f.right.b.deal,what:={x.receipt.what with forKey:=f.right.b.key}}
def eventAt (f : Claim) (x : Tranche) (n : Nat) : Event :=
  let a := allocate f x
  let b := (reduced f n).b
  ⟨⟨x.uid,b.deal,b.key,b.debtor,b.creditor,f.insurer,x.receipt.time⟩,
    .expense (.insurance f.loss ⟨x.event,b,a⟩ f.liable)
      ⟨x.uid,a,x.receipt.what.units⟩,some x.known⟩

def step (f : Claim) (x : Tranche) (t : Moment) (n : Nat) :=
  if same f x && decide (n≤f.right.b.units ∧ x.receipt.what.units≤f.duty.units) then change (reduced f n) (eventAt f x n) t true else none

theorem step_iff (f x t n z) : step f x t n=some z ↔
    same f x=true ∧ n≤f.right.b.units ∧ x.receipt.what.units≤f.duty.units ∧
      Change (reduced f n) (eventAt f x n) t true z := by
  rw [←change_iff]
  unfold step
  split
  · next w => simp only [Bool.and_eq_true,decide_eq_true_eq] at w; simp [w.1,w.2.1,w.2.2]
  · next w =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at w
    apply iff_of_false (by intro k; cases k)
    rintro ⟨h,i,j,_⟩; exact w ⟨h,i,j⟩

theorem part {f x t n z} (a : step f x t n=some z) :
    z.acquired.b.units=min x.receipt.what.units n ∧ z.prior.b.units=n-x.receipt.what.units ∧
    z.acquired.b.creditor=f.insurer ∧ z.acquired.b.debtor=f.liable ∧
    z.atDate=x.receipt.time ∧ x.receipt.time.through x.known=true ∧ x.known.through t=true ∧
    Qualifies f.duty x.receipt ∧ ¬ Qualifies f.right.b x.receipt := by
  obtain ⟨u,_,_,⟨d,h,s,w⟩,_,_,_,_,_,_,_,p,q,_,j⟩ := (step_iff ..).mp a
  obtain ⟨_,_,_,_,_,_,e,_,_,_,ne,g,_⟩ := (facts ..).mp u
  change some x.known=some d at h
  cases h
  rw [q,p]
  refine ⟨Nat.min_comm ..,?_,rfl,e.symm,j,s,w,g,fun h => ne (g.2.1.symm.trans h.2.1)⟩
  simp only [reduced,eventAt,count]; omega

def two (f : Claim) (x y : Tranche) (t : Moment) := do
  if Trace.ordered [x.receipt,y.receipt] &&
      Many.distinct [x.uid,y.uid,x.receipt.uid,y.receipt.uid] &&
      decide (x.receipt.what.units+y.receipt.what.units≤f.duty.units) then
    let a ← step f x t f.right.b.units
    let b ← step f y t a.prior.b.units
    some (a,b)
  else none

theorem both (f x y t a b) : two f x y t=some (a,b) ↔
    Trace.Admissible [x.receipt,y.receipt] ∧
    Many.Distinct [x.uid,y.uid,x.receipt.uid,y.receipt.uid] ∧
    x.receipt.what.units+y.receipt.what.units≤f.duty.units ∧
    step f x t f.right.b.units=some a ∧ step f y t a.prior.b.units=some b := by
  unfold two
  split
  · next u =>
    simp only [Bool.and_eq_true,Trace.ordered_iff,Many.distinct_iff,decide_eq_true_eq] at u
    simp [u.1.1,u.1.2,u.2,Option.bind_eq_some,and_assoc]
  · next u =>
    simp only [Bool.and_eq_true,Trace.ordered_iff,Many.distinct_iff,decide_eq_true_eq] at u
    apply iff_of_false (by intro k;cases k)
    rintro ⟨p,q,l,_⟩
    exact u ⟨⟨p,q⟩,l⟩

theorem cap {f x y t a b} (ok : two f x y t=some (a,b)) :
    a.acquired.b.units+b.acquired.b.units=
      min (x.receipt.what.units+y.receipt.what.units) f.right.b.units ∧
    a.acquired.b.units+b.acquired.b.units+b.prior.b.units=f.right.b.units ∧
    a.atDate.earlier b.atDate=true := by
  obtain ⟨ord,_,_,h,k⟩ := (both ..).mp ok
  obtain ⟨i,j,_,_,d,_⟩ := part h
  obtain ⟨u,v,_,_,e,_⟩ := part k
  refine ⟨by omega,by omega,?_⟩
  rw [d,e,Moment.before_iff]
  cases ord with
  | cons _ _ _ p => exact (p _ (List.mem_cons_self ..)).2
end Dogma.Cession.Policy

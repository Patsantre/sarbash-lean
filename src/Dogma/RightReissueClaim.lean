import Dogma.RightReissue



set_option autoImplicit false
namespace Dogma.RightReissue
open Backing Backing.Return Backing.Return.RetainedRight
open Backing.Return.RetainedRight.Common
open Cession (Share Right)

def past (f : File) := posted (current f).rows

def resolve (b : Book) (f : File) (e : Event) : Option (Lot × Share) :=
  if b.link = f.first.link ∧ e.time.through f.cut = true ∧ b.link.main.direct e = true then
    match replay b none (past f) with
    | some (some l) => (release b l e).map (fun p => (l,p))
    | _ => none
  else none

def Transfer (b : Book) (f : File) (e : Event) (l : Lot) (p : Share) :=
  b.link = f.first.link ∧ e.time.through f.cut = true ∧ Qualifies b.link.main e ∧
  Chain b none (past f) (some l) ∧
  ∃ v, Unique b e (.back l.receipt.uid) v ∧ Division l.held e v p

theorem resolve_iff (b f e l p) :
    resolve b f e = some (l,p) ↔ Transfer b f e l p := by
  unfold resolve Transfer
  simp only [← release_iff,← replay_iff,direct_iff]
  split
  · rename_i h
    rw [and_iff_right h.1,and_iff_right h.2.1,and_iff_right ((direct_iff ..).mp h.2.2)]
    cases replay b none (past f) with
    | none => simp
    | some s =>
      cases s with
      | none => simp
      | some m =>
        by_cases eq : m=l <;> simp [eq,Option.map_eq_some']
  · rename_i h
    simp only [← direct_iff]
    apply iff_of_false (by simp)
    exact fun x => h ⟨x.1,x.2.1,x.2.2.1⟩

structure Finding where
  lot : Lot
  part : Share
  prior : Report
  counter : Report
  final : Report
  opposite : Report

def run (v : Reading) (id : Evidence) (b : Book) (f : File) (e : Event) : List Finding :=
  match resolve b f e with
  | none => []
  | some (l,p) =>
    (together v id f).bind fun x =>
    ((together v id (add f e)).filter fun y =>
      y.1.applies == x.1.applies && y.2.applies == x.2.applies).map fun y =>
        ⟨l,p,x.1,x.2,y.1,y.2⟩

def Admissible (v : Reading) (id : Evidence) (b : Book) (f : File) (e : Event) (z : Finding) :=
  Transfer b f e z.lot z.part ∧ Whole v id f z.prior z.counter ∧
  Whole v id (add f e) z.final z.opposite ∧
  z.final.applies=z.prior.applies ∧ z.opposite.applies=z.counter.applies

theorem run_iff (v id b f e z) :
    z ∈ run v id b f e ↔ Admissible v id b f e z := by
  unfold run Admissible
  rw [← resolve_iff,← pair_iff,← pair_iff]
  cases resolve b f e with
  | none => simp
  | some lp =>
    rcases lp with ⟨l,p⟩
    simp only [Joint.collect,List.mem_map,List.mem_filter,Bool.and_eq_true,beq_iff_eq]
    constructor
    · rintro ⟨⟨a,c⟩,x,⟨d,g⟩,⟨y,u,w⟩,rfl⟩
      exact ⟨rfl,x,y,u,w⟩
    · rintro ⟨eq,x,y,u,w⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
      exact ⟨_,x,_,⟨y,u,w⟩,rfl⟩

def check (v : Reading) (id : Evidence) (b : Book) (f : File) (e : Event) (offer : Lot) :=
  (run v id b f e).filter (fun z => decide (z.lot = offer))

theorem check_iff (v id b f e offer z) :
    z ∈ check v id b f e offer ↔ Admissible v id b f e z ∧ z.lot = offer := by
  simp [check,List.mem_filter,run_iff]


theorem unique {v w id i b f e x y z u}
    (a : z ∈ check v id b f e x) (d : u ∈ check w i b f e y) :
    x=y ∧ z.part=u.part := by
  obtain ⟨k,rfl⟩ := (check_iff ..).mp a
  obtain ⟨h,rfl⟩ := (check_iff ..).mp d
  exact Prod.mk.inj (Option.some.inj (((resolve_iff ..).mpr k.1).symm.trans
    ((resolve_iff ..).mpr h.1)))

theorem priorReceipt {v id b f e z} (h : z ∈ run v id b f e) :
    Signed f.rows z.lot.receipt ∧ z.lot.receipt.time.through f.cut = true ∧ Title b z.lot := by
  obtain ⟨a,k,_⟩ := (run_iff ..).mp h
  obtain ⟨m,t⟩ := origin a.2.2.2.1
  have u := (posted_iff k.1.2.2.1 _).mp m
  have d := (present f (accept z.lot.receipt)).mp u
  exact ⟨d.1,d.2,t⟩

theorem cannotRevive {v id b f e z xs ys} {i : Event} (h : z ∈ run v id b f e)
    (seq : past f=xs++ys) (old : i ∈ xs) (closed : Chain b none xs none) :
    i.uid ≠ z.lot.receipt.uid := by
  obtain ⟨a,k,_⟩ := (run_iff ..).mp h
  have ord : Trace.Admissible (past f) := k.2.1.2.2.1.1.1
  have steps := a.2.2.2.1
  rw [seq] at ord steps
  exact expired ord old closed steps

theorem agrees {v id b f e z} (h : z ∈ run v id b f e) :
    z.lot.held.b.units = z.prior.debt.balance := by
  obtain ⟨⟨same,_,_,chain,_⟩,⟨g,a,_⟩,_⟩ := (run_iff ..).mp h
  have seen : ∀ i ∈ past f, i.time.through f.cut = true := by
    intro i m
    exact ((present f (accept i)).mp ((posted_iff g.2.2.1 i).mp m)).2
  have ne : b.link.main.debtor ≠ b.link.main.creditor := by
    rw [same]; exact a.2.2.1.1.2.1
  have r := conservation chain ne seen
  rw [same] at r
  obtain ⟨_,x,y⟩ := (counted_iff ..).mp a.1
  change 0 + received (request (current f) f.first).lane (request (current f) f.first).cut =
    z.lot.held.b.units + paid (request (current f) f.first).lane (request (current f) f.first).cut at r
  rw [x,y] at r
  have u := (accounts a).2.2.1
  omega


theorem continues {v id b f e z} (h : z ∈ run v id b f e) :
    replay b none (past (add f e)) = some (rest z.lot z.part) := by
  obtain ⟨⟨_,time,q,chain,w,j,d⟩,_⟩ := (run_iff ..).mp h
  have a : Step b (some z.lot) e (rest z.lot z.part) :=
    Or.inr ⟨q,w,z.part,j,d,rfl⟩
  unfold past
  rw [current_add f e time,add,posted_add,append]
  change ((replay b none (past f)).bind _) = _
  rw [(replay_iff ..).mpr chain]
  simp [replay,(step_iff ..).mpr a]



theorem settlement {v id b f e z} (h : z ∈ run v id b f e) :
    z.final.debt.balance + e.what.units = z.prior.debt.balance ∧
    z.final.back = z.prior.back + e.what.units ∧ z.opposite = z.counter ∧
    z.final.subject = .right z.lot.held.b.key ∧
    z.lot.held.b.creditor = z.prior.debt.debtor ∧
    z.part.prior = {z.lot.held with b:={z.lot.held.b with units:=z.final.debt.balance}} ∧
    z.part.acquired = {z.lot.held with b:={z.lot.held.b with
      creditor:=z.prior.debt.creditor,units:=e.what.units}} ∧
    z.part.source = e.uid ∧ z.part.atDate = e.time := by
  obtain ⟨⟨same,time,back,_,w,_,d⟩,x,y,_,other⟩ := (run_iff ..).mp h
  rw [same] at back
  have a := (List.mem_filter.mp ((pair_iff ..).mpr x)).1
  have c := (List.mem_filter.mp ((pair_iff ..).mpr y)).1
  rw [current_add f e time] at c
  obtain ⟨_,_,paid,balance,_,counter⟩ := partialReturn a c other time back
  obtain ⟨obj,eq,deb,prior,ret,num,day,_⟩ :=
    returnShare a c other time back (agrees h) ((shares_iff _ _ w _).mpr d)
  exact ⟨balance,paid,counter,eq.trans obj,deb,prior,ret,num,day⟩

theorem closed_iff {v id b f e z} (h : z ∈ run v id b f e) :
    replay b none (past (add f e)) = some none ↔ e.what.units = z.prior.debt.balance := by
  obtain ⟨m,_,_,_,_,p,_⟩ := settlement h
  rw [continues h]
  simp [rest,p]
  omega

theorem claim {v id b f e z} (h : z ∈ run v id b f e) :
    f.invalid=.yes ∧ z.final.debt.basis=.restitution ∧
    z.final.rights = ⟨0,z.final.debt.balance⟩ ∧ z.opposite.rights.contractual=0 ∧
    z.final.debt.id=b.link.main.key ∧ z.final.debt.debtor=b.link.main.debtor ∧
    z.final.debt.creditor=b.link.beneficiary ∧
    z.final.debt.due=(if f.first.deadline.through f.cut then z.final.debt.balance else 0) ∧
    (∀ n, z.final.cover ≠ .accessory .contract n) := by
  obtain ⟨h1,_,⟨g,a,c,_⟩,_⟩ := (run_iff ..).mp h
  obtain ⟨_,_,k,deb,cred,basis,_,due⟩ := a.2.2.1
  obtain ⟨rights,_,balance,_,no⟩ := accounts a
  have tied : Tied f.first.link := g.2.2.2.2.2.2.2.2.1.1
  rw [h1.1,rights,(accounts c).1]
  exact ⟨g.1,basis,by rw [←balance,Nat.add_sub_cancel],rfl,k,deb,
    cred.trans tied.2.2.2.1.symm,due,no⟩

theorem secured_iff (v id b f e z k n) :
    z ∈ run v id b f e ∧ z.final.cover=.accessory k n ↔
    Transfer b f e z.lot z.part ∧ Whole v id f z.prior z.counter ∧
    Frame (current (add f e)) ∧
    Secured v (request (current (add f e)) f.first) z.final k n ∧
    Law v (request (current (add f e)) f.second) z.opposite ∧
    CommonFacts id (add f e) z.final z.opposite ∧
    z.final.applies=z.prior.applies ∧ z.opposite.applies=z.counter.applies := by
  rw [run_iff,← RetainedRight.secured_iff,line_iff]
  constructor
  · rintro ⟨⟨a,r,⟨g,x,y,j⟩,u⟩,c⟩; exact ⟨a,r,g,⟨x,c⟩,y,j,u⟩
  · rintro ⟨a,r,g,⟨x,c⟩,y,j,u⟩; exact ⟨⟨a,r,⟨g,x,y,j⟩,u⟩,c⟩


theorem complete {v id b f e z} (h : z ∈ run v id b f e)
    (full : e.what.units = z.prior.debt.balance) :
    z.final.debt.balance = 0 ∧ (∀ k n, z.final.cover ≠ .accessory k n) ∧
    replay b none (past (add f e)) = some none := by
  have s := (settlement h).1
  have a := ((run_iff ..).mp h).2.2.1.2.1
  have r := (accounts a).2.2.1
  refine ⟨by omega,?_,(closed_iff h).mpr full⟩
  intro k n c
  obtain ⟨_,_,_,pos,small,_⟩ := onlyReturn a c
  omega



theorem zeroPrefix {v id b f e z xs ys} (h : z ∈ run v id b f e)
    (seq : past f=xs++ys)
    (paid : volume (issue f.first.link.main) f.cut xs = volume f.first.link.main f.cut xs) :
    Chain b none xs none ∧ (∀ i ∈ xs, i.uid ≠ z.lot.receipt.uid) := by
  obtain ⟨⟨same,_,_,steps,_⟩,⟨g,a,_⟩,_⟩ := (run_iff ..).mp h
  have seen : ∀ i ∈ xs, i.time.through f.cut = true := by
    intro i m
    have mem : i ∈ past f := seq.symm ▸ (show i ∈ xs++ys from Joint.append.mpr (.inl m))
    exact ((present f (accept i)).mp ((posted_iff g.2.2.1 i).mp mem)).2
  have ne : b.link.main.debtor ≠ b.link.main.creditor := by
    rw [same]; exact a.2.2.1.1.2.1
  have all := (replay_iff ..).mpr steps
  rw [seq,append,Option.bind_eq_some] at all
  obtain ⟨s,k,_⟩ := all
  have path := (replay_iff ..).mp k
  cases s with
  | none => exact ⟨path,fun _ m => cannotRevive h seq m path⟩
  | some l =>
    have bal := conservation path ne seen
    rw [same,paid] at bal
    have pos := (origin path).2.2.1
    simp only [amount] at bal
    omega

end Dogma.RightReissue

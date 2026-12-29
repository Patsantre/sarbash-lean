import Dogma.SwapKinds
import Dogma.TemporaryUse
import Dogma.BatchProtection

set_option autoImplicit false
namespace Dogma.SwapKinds
open Exchange Exchange.Dependency




def Lost (r : Reading) (p : Paper) (x y : Clauses) :=
  assess r p x = some .sale ∧ assess r p y = some .excluded

theorem lost_iff (r : Reading) (p : Paper) (x y : Clauses) :
    Lost r p x y ↔ Features p ∧ Known p.left p.right x ∧ Known p.left p.right y ∧
      Dependence r p.left p.right x ∧ ¬ Dependence r p.left p.right y := by
  rw [Lost,sale_iff,excluded_iff]
  constructor
  · rintro ⟨⟨hx,s,c,u⟩,hy,no⟩
    exact ⟨(corresponds_iff p).mpr ⟨s,c⟩,hx,hy,u,fun v => no s ⟨c,v⟩⟩
  · rintro ⟨f,hx,hy,u,no⟩
    obtain ⟨s,c⟩ := (corresponds_iff p).mp f
    exact ⟨⟨hx,s,c,u⟩,hy,fun _ v => no v.2⟩



theorem removal_iff (p : Paper) (x y : Clauses) :
    Lost .influence p x y ↔ Features p ∧ Known p.left p.right x ∧
      Known p.left p.right y ∧ Dependence .influence p.left p.right x ∧
      Constant p.right y.onLeft ∧ Constant p.left y.onRight := by
  rw [lost_iff,independent_iff]



theorem noSameSale {r : Reading} {p : Paper} {x y : Clauses} (h : Lost r p x y) :
    (∃ s, Realizes r p x s ∧
      p.left.matches ⟨s.buyer,s.seller,.doAct,.thing s.thing,p.left.units⟩ = true ∧
      p.right.matches ⟨s.seller,s.buyer,.doAct,.money s.currency,s.price⟩ = true ∧
      Bilateral.exchange s.deal s.seller s.buyer p.links (aims p) = true) ∧
    ∀ t, ¬ Realizes r p y t := by
  obtain ⟨s,c⟩ := ((sale_iff ..).mp h.1).2
  exact ⟨⟨s,c,claims c.1⟩,((excluded_iff ..).mp h.2).2⟩

theorem lossWitness {r : Reading} {p : Paper} {x y : Clauses} (h : Lost r p x y) :
    Character.Different p.right x.onLeft y.onLeft ∨
    Character.Different p.left x.onRight y.onRight := by
  obtain ⟨f,hx,hy,u,v⟩ := (lost_iff ..).mp h
  apply witness r _ _ _ _ hy ((linked_iff r f.1 hx).mpr u)
  rw [← Bool.not_eq_true,linked_iff r f.1 hy]
  exact v




def steps (p : Paper) (cash lot : Nat) : Clauses :=
  ⟨.receive p.right.key cash,.receive p.left.key lot⟩

theorem bounds (p : Paper) (cash lot : Nat) :
    usableBoth p.left p.right (steps p cash lot) = true ↔
      cash ≤ p.right.units ∧ lot ≤ p.left.units := by
  simp [usableBoth,usable,steps,fits,test]

theorem steps_iff (r : Reading) (p : Paper) (cash lot : Nat) :
    assess r p (steps p cash lot) = some .sale ↔
      Features p ∧ cash ≤ p.right.units ∧ lot ≤ p.left.units ∧ (0 < cash ∨ 0 < lot) := by
  have b := bounds p cash lot
  simp only [assess,b,ite_eq_right_iff,ite_eq_left_iff]
  by_cases f : Features p
  · simp [f,content_iff,linked,show (steps p cash lot).onLeft = .receive p.right.key cash
      from rfl,show (steps p cash lot).onRight = .receive p.left.key lot from rfl,
      threshold,f.1,f.1.reverse]
    <;> omega
  · simp [f,content_iff]

theorem zero (r : Reading) (p : Paper) :
    assess r p (steps p 0 0) = some .excluded := by
  have k := (bounds p 0 0).mpr ⟨Nat.zero_le _,Nat.zero_le _⟩
  have no : assess r p (steps p 0 0) ≠ some .sale := by simp [steps_iff]
  simp [assess,k] at no ⊢
  simp_all

theorem erase_iff (r : Reading) (p : Paper) (n : Nat) :
    Lost r p (steps p n 0) (steps p 0 0) ↔
    Features p ∧ 0 < n ∧ n ≤ p.right.units := by
  simp [Lost,zero,steps_iff,and_comm]


theorem reverseDirection (r : Reading) (p : Paper) (n m : Nat)
    (old : assess r p (steps p n 0) = some .sale) :
    assess r p (steps p 0 m) = some .sale ↔ 0 < m ∧ m ≤ p.left.units := by
  have f := ((steps_iff ..).mp old).1
  simp [steps_iff,f,and_comm]

inductive Priority where
  | leftFirst | together | rightFirst
  deriving Repr, DecidableEq

structure File where
  text : Paper
  conditions : Option Clauses
  leftAt : Moment
  rightAt : Moment
  rules : Rules := {}
  deriving Repr, DecidableEq



def priority (f : File) :=
  if f.leftAt.earlier f.rightAt then Priority.leftFirst
  else if f.rightAt.earlier f.leftAt then .rightFirst else .together

theorem priority_iff (f : File) :
    (priority f = .leftFirst ↔ f.leftAt.earlier f.rightAt = true) ∧
    (priority f = .together ↔ f.leftAt = f.rightAt) ∧
    (priority f = .rightFirst ↔ f.rightAt.earlier f.leftAt = true) := by
  unfold priority
  rcases Moment.total f.leftAt f.rightAt with h|h|h
  · have j : f.rightAt.earlier f.leftAt ≠ true := by
      simp only [Ne,Moment.before_iff] at h ⊢; omega
    have k : f.leftAt ≠ f.rightAt := by
      intro eq; rw [eq,Moment.before_iff] at h; omega
    simp [h,j,k]
  · simp [h,Moment.before_iff]
  · have j : f.leftAt.earlier f.rightAt ≠ true := by
      simp only [Ne,Moment.before_iff] at h ⊢; omega
    have k : f.leftAt ≠ f.rightAt := by
      intro eq; rw [eq,Moment.before_iff] at h; omega
    simp [h,j,k]

def inspect (r : Reading) (f : File) :=
  (priority f, f.conditions.bind (assess r f.text))

theorem schedule (r : Reading) (f : File) (l d : Moment) (law : Rules) :
    (inspect r { f with leftAt := l, rightAt := d, rules := law }).2 = (inspect r f).2 := rfl

theorem inspect_iff (r : Reading) (f : File) (q : Priority) :
    inspect r f = (q,some .sale) ↔ priority f = q ∧
      ∃ c, f.conditions = some c ∧ Known f.text.left f.text.right c ∧
        ∃ s, Realizes r f.text c s := by
  cases h : f.conditions <;> simp [inspect,h,sale_iff]




def usePaper (s : Bilateral.Use.Agreement) : Paper :=
  ⟨Bilateral.Use.outbound s,Bilateral.Use.inbound s,s.made,none,[]⟩

def dates : Clauses := ⟨.outside,.outside⟩

theorem freeUse {xs a s} (h : Bilateral.Use.chosen xs a s = true) (r : Reading) :
    let p := usePaper s
    Bilateral.twoSided s.deal s.owner s.user .performances p.links = true ∧
    p.left.object = p.right.object ∧ Bilateral.Use.different .act s = true ∧
    Known p.left p.right dates ∧ ¬ Dependence r p.left p.right dates ∧
    assess r p dates = some .excluded := by
  obtain ⟨_,both,_,_,diff,_⟩ := Bilateral.Use.obligations h
  refine ⟨both,rfl,diff,(known_iff ..).mp rfl,?_,?_⟩
  · cases r with
    | influence => exact (independent_iff ..).mpr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    | required =>
      rintro (v|v) <;> exact Nat.lt_irrefl 0 (v.1 true 0 (Nat.zero_le _) rfl)
  · simp [assess,content,usePaper,Bilateral.Use.inbound,isMoney,
      usableBoth,usable,dates,fits,test]





namespace Post

def minimum (p : Paper) (whole : Bool) := if whole then p.left.units else 1

def order (f : File) (rate : Nat) (whole : Bool) : Batch.Order :=
  { supply := ⟨f.text.left,true,false,false,[⟨.terms,f.text.left.key,none,none⟩]⟩
    cash := f.text.right
    divisiblePrice := true
    unitPrice := rate
    sequence := if whole then .afterAll else .calendar
    due := f.rightAt
    rules := f.rules }

theorem kind (r : Reading) (p : Paper) (whole : Bool) :
    assess r p (steps p 0 (minimum p whole)) = some .sale ↔ Features p := by
  rw [steps_iff]
  refine ⟨And.left,fun f => ⟨f,?_⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,n,_⟩ := f
  cases whole <;> simp [minimum] <;> omega




theorem maturity (f : File) (rate : Nat) (whole : Bool) (z : Batch.Totals)
    (t : Moment) (b : Bool) (pos : 0 < z.taken) (bound : z.taken ≤ f.text.left.units) :
    Batch.mature (order f rate whole) z t = true ↔
      f.rightAt.earlier t = true ∧
      test b z.taken (steps f.text 0 (minimum f.text whole)).onRight = true := by
  rw [Batch.ready_iff]
  cases whole <;> simp [order,Batch.Order.lot,steps,minimum,test] <;> omega



def measure (r : Reading) (f : File) (rate : Nat) (whole : Bool)
    (xs : Batch.Entries) (t : Moment) :=
  if (inspect r f).2 == some .sale && priority f == .leftFirst &&
      f.conditions == some (steps f.text 0 (minimum f.text whole)) &&
      decide (0 < volume f.text.left t xs)
  then Batch.view .author .suspend (order f rate whole) xs t
  else none

theorem measure_iff (r : Reading) (f : File) (rate : Nat) (whole : Bool)
    (xs : Batch.Entries) (t : Moment) (q : Batch.Position) :
    measure r f rate whole xs t = some q ↔
      Features f.text ∧ f.leftAt.earlier f.rightAt = true ∧
      f.conditions = some (steps f.text 0 (minimum f.text whole)) ∧
      0 < volume f.text.left t xs ∧ Batch.Compatible (order f rate whole) xs t ∧
      ∃ z : Batch.Totals, Received f.text.left t xs z.taken ∧
        Received f.text.right t xs z.paid ∧
        Batch.protect .author .suspend (order f rate whole) z t = q := by
  by_cases e : f.conditions = some (steps f.text 0 (minimum f.text whole))
  · have gate (u : Bool) (v : Option Batch.Position) :
        (if u then v else none) = some q ↔ u = true ∧ v = some q := by cases u <;> simp
    rw [measure,gate,Batch.reading_iff]
    simp only [inspect,e,Option.bind,Bool.and_eq_true,beq_iff_eq,kind,
      (priority_iff f).1,decide_eq_true_eq,true_and,and_assoc]
    rfl
  · simp [measure,e]



theorem limit {r f rate whole xs t n} (h : measure r f rate whole xs t = some (.fixed n))
    (z : Batch.Totals) (tot : Batch.totals (order f rate whole) xs t = some z)
    (act : Batch.active (order f rate whole) z t) (m : Nat) :
    m ≤ n ↔ m ≤ f.text.right.units - z.paid ∧
      m ≤ f.rules.suspend.agreed.getD (Batch.deficiency (order f rate whole) z) ∧
      ∀ k, f.rules.suspend.mandatory = some k → m ≤ k := by
  unfold measure at h
  split at h
  · simp only [Batch.view,tot,Option.map,Option.some.injEq] at h
    have le := Batch.extent_iff .suspend (order f rate whole) z t act m
    rw [h] at le
    simpa [Batch.openPrice,cap,order] using le
  · contradiction
end Post
end Dogma.SwapKinds

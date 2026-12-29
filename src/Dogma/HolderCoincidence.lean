import Dogma.HolderCoincidenceOrder
import Dogma.PluralEarlier




set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Dogma.Plural.HolderCoincidence
open Active External External.Schedule BurdenSeveral BurdenSeveral.Portions
open External.Schedule.Expense (Request names duty size)
open Dogma.Cession.Policy.Insurance.Batch (Perm Ordered chronological chronological_iff)

inductive Timing where
  | exactMarks
  | unresolved
  deriving Repr, DecidableEq



structure Record where
  r : Request
  timing : Timing
  dependenciesKnown : Evidence
  edges : List (Key × Key)
  deriving Repr, DecidableEq

def rows (r : Request) := wires r.x
def atRight (r : Request) (k : Person) := External.pool r.x.c r.payer k
def groupRows (r : Request) (xs : List Wire) (k : Person) := xs.filter (atRight r k)


def taken (r : Request) (xs : List Wire) (f : Portion.Pick) (k : Person) :=
  Portion.amount f allIn (Portions.due r k) (groupRows r xs k)
def unpaid (r : Request) (xs : List Wire) (k : Person) :=
  Portions.due r k - value allIn (groupRows r xs k)
def foreignPart (r : Request) : Portion.Pick := fun w => !(Payout.own r w)
def book (r : Request) (xs : List Wire) : Payout.Ledger :=
  ⟨value (Payout.own r) xs, sumOf (taken r xs (Payout.own r)) (Payout.rights r),
   sumOf (taken r xs (foreignPart r)) (Payout.rights r),
   sumOf (unpaid r xs) (Payout.rights r)⟩

def answer (r : Request) (xs : List Wire) : Payout.Answer :=
  let l := book r xs
  ⟨l, Payout.settle r l⟩

def check (b : Record) :=
  let r := b.r
  let x := r.x
  let ws := rows r
  b.timing==.exactMarks && b.dependenciesKnown==.yes && b.edges.all (link ws) &&
    Payout.inScopeOf r && x.complete==.yes && decide (0<x.c.scale) &&
    (letters x).all (coherent x) && Many.distinct (External.ids x) &&
    chronological (stamps ws) &&
    ws.all (fun w => authentic x.c w && allows x w==some true) &&
    (Payout.rights r).all (fun k => safe (Portions.due r k) (groupRows r ws k))

def inspect (b : Record) : Option Payout.Answer :=
  if check b then some (answer b.r (rows b.r)) else none

def Measured (r : Request) :=
  ∀ k∈holders r, ∃ q n, Right r.x.c r.payer k q ∧ n*q.count=q.total*r.x.c.scale

def Received (r : Request) (w : Wire) :=
  w.what.giver∈names r ∧ w.what.recipient∈holders r ∧
  Qualifies ((duty r).route w.what.giver w.what.recipient) w ∧
  (wholeThing (group r.x.c)=false ∨ w.what.units=size r)

theorem received_iff (r : Request) (w) : authentic r.x.c w=true ↔ Received r w := by
  simp [Received,authentic,about,endpoints,rightSize,direct_iff,and_assoc,
    names,holders,duty,Expense.size]

private theorem limits (r : Request) (s : fromAll r.x.c=true)
    (i : r.payer∈names r) (j : r.holder∈holders r) :
    ((∀ k∈Payout.rights r, ticks r.x.c r.payer k=some (Portions.due r k)) ∧
      sumOf (Portions.due r) (Payout.rights r)=size r) ↔ Measured r := by
  constructor
  · rintro ⟨h,_⟩ k m
    have t : ∃ n, ticks r.x.c r.payer k=some n := by
      cases a : toAll r.x.c with
      | true => exact ⟨_,(allOrEach _ _ _ _ s a ((endpoints ..).mpr ⟨i,m⟩)).mpr rfl⟩
      | false => exact ⟨_,h _ (by simpa [Payout.rights,a] using m)⟩
    obtain ⟨n,u⟩ := t
    obtain ⟨q,y,z⟩ := (measured ..).mp u
    exact ⟨q,n,y,z⟩
  intro h
  have t (k) (m : k∈holders r) : ∃ n, ticks r.x.c r.payer k=some n := by
    obtain ⟨q,n,a,e⟩ := h k m
    exact ⟨n,(measured ..).mpr ⟨q,a,e⟩⟩
  refine ⟨?_,Payout.limits _ s i j t⟩
  intro k m
  have u : k∈holders r := by
    unfold Payout.rights at m
    split at m
    · simp at m
      exact m.symm ▸ j
    exact m
  obtain ⟨n,a⟩ := t k u
  simp [Portions.due,a]



structure Fit (b : Record) : Prop where
  time : b.timing=.exactMarks
  known : b.dependenciesKnown=.yes
  links : ∀ e∈b.edges, Prior (rows b.r) e
  solidary : fromAll b.r.x.c=true
  payer : b.r.payer∈names b.r
  holder : b.r.holder∈holders b.r
  measured : Measured b.r
  complete : b.r.x.complete=.yes
  scale : 0<b.r.x.c.scale
  mail : ∀ p∈letters b.r.x, coherent b.r.x p=true
  ids : Many.Distinct (External.ids b.r.x)
  ordered : Ordered (stamps (rows b.r))
  receipts : ∀ w∈rows b.r, Received b.r w ∧ Counts b.r.x w
  independent : ∀ k∈Payout.rights b.r,
    value allIn (groupRows b.r (rows b.r) k) ≤ Portions.due b.r k ∨
    Many.Distinct (stamps (groupRows b.r (rows b.r) k))

theorem Fit.amounts {b} (g : Fit b) :
    ∀ k∈Payout.rights b.r, ticks b.r.x.c b.r.payer k=some (Portions.due b.r k) :=
  ((limits _ g.solidary g.payer g.holder).mpr g.measured).1

theorem Fit.total {b} (g : Fit b) :
    sumOf (Portions.due b.r) (Payout.rights b.r)=size b.r :=
  ((limits _ g.solidary g.payer g.holder).mpr g.measured).2

theorem check_iff (b) : check b=true ↔ Fit b := by
  have a : about b.r.x.c b.r.payer b.r.holder=true ↔
      b.r.payer∈names b.r ∧ b.r.holder∈holders b.r := endpoints ..
  simp only [check,Payout.inScopeOf,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true,link_iff,Many.distinct_iff,chronological_iff,permitted,safe_iff,received_iff b.r,a,and_assoc]
  exact ⟨fun ⟨t,u,l,s,p,k,m,n,c,a,h,i,o,r,v⟩ =>
    ⟨t,u,l,s,p,k,(limits _ s p k).mp ⟨m,n⟩,c,a,h,i,o,r,v⟩,
    fun g => ⟨g.time,g.known,g.links,g.solidary,g.payer,g.holder,g.amounts,g.total,g.complete,
     g.scale,g.mail,g.ids,g.ordered,g.receipts,g.independent⟩⟩

theorem quota {b} (g : Fit b) {k} (m : k∈Payout.rights b.r) :
    ∃ q, Right b.r.x.c b.r.payer k q ∧
      Portions.due b.r k*q.count=q.total*b.r.x.c.scale :=
  (measured ..).mp (g.amounts k m)

theorem wireIDs {b} (g : Fit b) : Many.Distinct ((rows b.r).map Item.uid) := by
  have h := g.ids
  unfold External.ids at h
  generalize (letters b.r.x).map (fun p => p.notice.uid)=xs at h
  induction xs with
  | nil => exact h
  | cons _ _ ih => cases h with | cons _ t => exact ih t

theorem validOrder {b ys} (g : Fit b) (p : Within (rows b.r) ys) :
    Ordered (stamps ys) ∧ (∀ e∈b.edges, Prior ys e) ∧
    ∀ a w t, ys=a++w::t → ∀ u∈t, w.uid≠u.uid :=
  ⟨p.same ▸ g.ordered, fun e m => (causal p e).mp (g.links e m),
    fun _ _ _ h => noReplay p (wireIDs g) h⟩

theorem oneRight {b ys} (g : Fit b) (p : Within (rows b.r) ys)
    {j k w u} (a : j∈Payout.rights b.r) (c : k∈Payout.rights b.r)
    (m : w∈groupRows b.r ys j) (n : u∈groupRows b.r ys k)
    (e : w.uid=u.uid) : w=u ∧ j=k := by
  have uniq {xs : List Wire} (d : Many.Distinct (xs.map Item.uid))
      (i : w∈xs) (l : u∈xs) : w=u := by
    induction xs with
    | nil => cases i
    | cons x xs ih =>
      cases d with
      | cons fresh tail =>
        rcases List.mem_cons.mp i with rfl|mi <;> rcases List.mem_cons.mp l with rfl|ml
        · rfl
        · exact (fresh (List.mem_map.mpr ⟨u,ml,e.symm⟩)).elim
        · exact (fresh (List.mem_map.mpr ⟨w,mi,e⟩)).elim
        exact ih tail mi ml
  have h := uniq (wireIDs g) ((p.perm.mem w).mpr (List.mem_filter.mp m).1)
    ((p.perm.mem u).mpr (List.mem_filter.mp n).1)
  subst u
  cases t : toAll b.r.x.c with
  | true => simp [Payout.rights,t] at a c; exact ⟨rfl,a.trans c.symm⟩
  | false =>
    have q := (List.mem_filter.mp m).2
    have v := (List.mem_filter.mp n).2
    simp [atRight,External.pool,t,g.solidary] at q v
    exact ⟨rfl,q.symm.trans v⟩

theorem everyPart {b ys} (g : Fit b) (p : Within (rows b.r) ys)
    (k) (m : k∈Payout.rights b.r) (f : Portion.Pick) :
    taken b.r (rows b.r) f k=taken b.r ys f k ∧
    unpaid b.r (rows b.r) k=unpaid b.r ys k :=
  ⟨stable g.ordered p _ _ ((safe_iff ..).mpr (g.independent k m)) f,
    congrArg (fun n => Portions.due b.r k - n) (sameValue (p.perm.filter (atRight b.r k)) allIn)⟩

theorem invariant {b ys} (g : Fit b) (p : Within (rows b.r) ys) :
    book b.r (rows b.r)=book b.r ys := by
  unfold book
  rw [sameValue p.perm, equalSum _ (taken b.r ys (Payout.own b.r)) _
      (fun k m => (everyPart g p k m _).1),
    equalSum _ (taken b.r ys (foreignPart b.r)) _ (fun k m => (everyPart g p k m _).1),
    equalSum _ (unpaid b.r ys) _ (fun k m => (everyPart g p k m allIn).2)]

theorem inspect_iff (b u) : inspect b=some u ↔ Fit b ∧
    (∃ ys, Within (rows b.r) ys) ∧
    ∀ ys, Within (rows b.r) ys → answer b.r ys=u := by
  rw [inspect,ite_some_none_eq_some,check_iff]
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨g,⟨_,original _⟩,fun ys p => by simp only [answer,invariant g p]⟩
  exact fun h => ⟨h.1,h.2.2 _ (original _)⟩

theorem conserved {b} (g : Fit b) (ys : List Wire) :
    let l := book b.r ys
    l.used+l.byOthers+l.unpaid=size b.r := by
  dsimp only
  rw [←g.total]
  simp only [book]
  induction Payout.rights b.r with
  | nil => rfl
  | cons k ks ih =>
    have t : taken b.r ys (Payout.own b.r) k + taken b.r ys (foreignPart b.r) k +
        unpaid b.r ys k = Portions.due b.r k := conservation ..
    simp only [sumOf]
    omega

def Paid (r : Request) (ys : List Wire) :=
  ∀ k∈Payout.rights r, value allIn (groupRows r ys k) ≥ Portions.due r k ∧
    taken r ys (foreignPart r) k=0

theorem full_iff {b} (g : Fit b) (ys : List Wire) :
    (book b.r ys).used=size b.r ↔ Paid b.r ys := by
  have h : (book b.r ys).used=size b.r ↔
      (book b.r ys).unpaid=0 ∧ (book b.r ys).byOthers=0 := by
    have c := conserved g ys
    dsimp only at c
    omega
  rw [h]
  simp only [book,Payout.zeroSum,unpaid,Nat.sub_eq_zero_iff_le,Paid,ge_iff_le]
  exact ⟨fun ⟨a,c⟩ k m => ⟨a k m,c k m⟩,
    fun f => ⟨fun k m => (f k m).1, fun k m => (f k m).2⟩⟩


theorem snapshot_eq {b} (g : Fit b) (z) (h : World b.r.x z) :
    Payout.snapshot b.r z = book b.r (rows b.r) := by
  have pickAll (k) (w) (m : w∈entries b.r.x b.r.payer k) :
      picked z.chosen w=true :=
    respects _ _ _ _ h w m true ((permitted ..).mpr
      (g.receipts w (List.mem_filter.mp m).1).2)
  have aux (xs : List Wire) (t : ∀ w∈xs, picked z.chosen w=true) (f : Portion.Pick) (n) :
      Portion.amount f (picked z.chosen) n xs=Portion.amount f allIn n xs ∧
      value (picked z.chosen) xs=value allIn xs := by
    induction xs generalizing n with
    | nil => exact ⟨rfl,rfl⟩
    | cons w ws ih =>
      have a := ih (fun u i => t u (.tail _ i)) (n-w.what.units)
      simp only [Portion.amount,Portion.units,t w (.head _),value,allIn,if_true] at a ⊢
      rw [a.1,a.2]; exact ⟨rfl,rfl⟩
  apply (Payout.Ledger.mk.injEq ..).mpr
  exact ⟨rfl,equalSum _ _ _ (fun k _ => (aux _ (pickAll k) _ _).1),
    equalSum _ _ _ (fun k _ => (aux _ (pickAll k) _ _).1),
    equalSum _ _ _ (fun k _ => congrArg (fun n => Portions.due b.r k - n)
      (aux _ (pickAll k) allIn 0).2)⟩

theorem old {b} (g : Fit b) (strict : Trace.Admissible (rows b.r)) :
    inspect b=Payout.run b.r := by
  have v : External.valid b.r.x=true := by
    simp only [External.valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.or_eq_true,
      List.all_eq_true,Many.distinct_iff,Trace.ordered_iff,and_assoc]
    exact ⟨g.complete,g.scale,.inl g.solidary,g.mail,g.ids,strict,
      fun w m => (received_iff ..).mpr (g.receipts w m).1⟩
  have s : Payout.Scope b.r :=
    ⟨g.solidary,g.payer,g.holder,g.amounts,g.total,(checked ..).mp v⟩
  have l := (Payout.ledger_iff ..).mpr ⟨s,snapshot_eq g⟩
  simp only [inspect,(check_iff ..).mpr g,if_true,Payout.run,l,Option.map,answer]



theorem calendar {b} (g : Fit b) (es) (h : Dated b.r.x es) :
    World b.r.x ⟨atEnd b.r.x (trace b.r.x es),rows b.r⟩ := by
  refine ⟨es,h,?_,?_,rfl⟩
  · intro w m a e
    have l := legacy _ _ _ _ h ((permitted ..).mpr (g.receipts w m).2)
    have u : true=a := Option.some.inj (l.symm.trans e)
    exact (decide_eq_true m).trans u
  change (rows b.r).filter (picked (rows b.r))=rows b.r
  have aux (xs : List Wire) (p : ∀ w∈xs,w∈rows b.r) : xs.filter (picked (rows b.r))=xs := by
    induction xs with
    | nil => rfl
    | cons w ws ih =>
      simp [List.filter,picked,p w (.head _),ih (fun u m => p u (.tail _ m))]
  exact aux _ (fun _ m => m)

theorem snapshot_iff (b l) :
    Fit b ∧ (∀ ys, Within (rows b.r) ys → book b.r ys=l) ↔
    Fit b ∧ (∃ z, World b.r.x z) ∧ (∀ z, World b.r.x z → Payout.snapshot b.r z=l) := by
  apply and_congr_right
  intro g
  constructor
  · intro h
    have d : Dated b.r.x [] := Schedule.sound _ [] _ _ (omitted ..)
    exact ⟨⟨_,calendar g [] d⟩,fun z w => (snapshot_eq g z w).trans (h _ (original _))⟩
  rintro ⟨⟨z,w⟩,h⟩ ys p
  rw [←invariant g p,←snapshot_eq g z w,h z w]



def relist (b : Record) (ws : List Wire) : Record :=
  {b with r:={b.r with x:={b.r.x with cash:=ws}}}

theorem idsPerm {b ws} (p : Within (rows b.r) (rows (relist b ws).r)) :
    Perm (External.ids b.r.x) (External.ids (relist b ws).r.x) :=
  (Perm.refl ((letters b.r.x).map (fun a : Mail.Packet => a.notice.uid))).append (p.perm.map Item.uid)

theorem reorderFit {b ws} (g : Fit b)
    (p : Within (rows b.r) (rows (relist b ws).r)) : Fit (relist b ws) := by
  refine ⟨g.time,g.known,fun e m => (causal p e).mp (g.links _ m),g.solidary,g.payer,
    g.holder,g.measured,g.complete,g.scale,g.mail,
    (Many.distinct_iff ..).mp ((idsPerm p).distinct.mp ((Many.distinct_iff ..).mpr g.ids)),
    p.same ▸ g.ordered,fun w m => g.receipts w ((p.perm.mem _).mpr m),?_⟩
  intro k m
  have t := p.perm.filter (atRight b.r k)
  rcases g.independent k m with h|h
  · exact .inl (Nat.le_trans (Nat.le_of_eq (sameValue t allIn).symm) h)
  exact .inr ((Many.distinct_iff ..).mp
    ((t.map Item.time).distinct.mp ((Many.distinct_iff ..).mpr h)))

theorem rerun {b ws} (g : Fit b)
    (p : Within (rows b.r) (rows (relist b ws).r)) :
    inspect b=inspect (relist b ws) := by
  let c := relist b ws
  have e : Payout.Separate b.r ↔ Payout.Separate c.r := by
    simp only [Payout.Separate,(idsPerm p).mem]
    rfl
  have sep : Payout.separateRows b.r=Payout.separateRows c.r :=
    Bool.eq_iff_iff.mpr (by rw [Payout.separate_iff,Payout.separate_iff,e])
  have ready (l) : Payout.ready b.r l=Payout.ready c.r l := by
    rw [Payout.ready,Payout.ready,sep]
    rfl
  have settled (l) : Payout.settle b.r l=Payout.settle c.r l := by
    rw [Payout.settle,Payout.settle,ready]
    rfl
  simp only [inspect,(check_iff ..).mpr g,(check_iff ..).mpr (reorderFit g p),if_true,
    answer,invariant g p,settled]
  rfl



theorem bound {b} (g : Fit b) (ys : List Wire) (f : Portion.Pick) :
    sumOf (taken b.r ys f) (Payout.rights b.r) ≤ value f ys := by
  have sub (test : Portion.Pick) (xs : List Wire) : value f (xs.filter test) ≤ value f xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons w ws ih =>
      rw [List.filter_cons]
      split
      · rw [value,value]; exact Nat.add_le_add_left ih _
      rw [value]; omega
  refine Nat.le_trans (Payout.sum_le _ (fun k => value f (groupRows b.r ys k)) _
    (fun k _ => Payout.part_le ..)) ?_
  cases a : toAll b.r.x.c with
  | true =>
    simp only [Payout.rights,a,if_true,sumOf,Nat.add_zero]
    exact sub _ _
  | false =>
    have d : Frame (duty b.r) := ((JointDuty.determined_iff ..).mp g.solidary).1
    have q (k) : atRight b.r k=Portion.receiver k := by
      funext w; simp [atRight,External.pool,g.solidary,a,Portion.receiver]
    simp only [Payout.rights,a,Bool.false_eq_true,if_false,groupRows,q,
      Payout.partition f (holders b.r) d.2.1]
    exact sub _ _

end Dogma.Plural.HolderCoincidence

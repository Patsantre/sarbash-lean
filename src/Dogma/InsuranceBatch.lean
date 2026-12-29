import Dogma.InsuranceBatchFacts
set_option autoImplicit false

namespace Dogma.Cession.Policy.Insurance.Batch
open Liability



structure Result where
  covered : Bool
  responsible : Bool
  received : Nat
  proved : Nat
  actual : Dogma.Account
  supported : Dogma.Account
  original : Right
  insurer : Right
  deriving Repr, DecidableEq

def acquire (f : Claim) (n : Nat) : Right :=
  {f.right with b:={f.right.b with creditor:=f.insurer,units:=n}}

def assess (f : Claim) (cash proof : Nat) (a b : Bool) : Result :=
  let s := settle f.right.b.units (if a && b then cash else 0)
  let k := settle f.right.b.units (if a && b then proof else 0)
  ⟨a,b,cash,proof,s,k,reduced f s.openAmount,acquire f s.credited⟩


def answers (d : Insurance.File) (f : Claim) (feed : List Tranche) (u t : Moment) :=
  let xs := seen feed u
  if u.through t && ready d f xs u then
    f.applicable.options.bind fun a => d.proof.responsible.options.map
      (assess f (given xs) (given (documented t xs)) a)
  else []

def proofs (feed : List Tranche) (u t : Moment) :=
  (documented t (seen feed u)).map fun x => (x.uid,x.receipt,x.known)

theorem proofs_iff (feed u t i e k) :
    (i,e,k) ∈ proofs feed u t ↔ ∃ x∈feed, x.uid=i ∧ x.receipt=e ∧ x.known=k ∧
      e.time.through u=true ∧ k.through t=true := by
  simp only [proofs,List.mem_map,documented_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨x,⟨m,h,v⟩,rfl,rfl,rfl⟩
    exact ⟨_,m,rfl,rfl,rfl,h,v⟩
  · rintro ⟨x,m,rfl,rfl,rfl,h,v⟩
    exact ⟨_,⟨m,h,v⟩,rfl,rfl,rfl⟩

theorem member (d f feed u t r) :
    r∈answers d f feed u t ↔
      u.through t=true ∧ Fit d f (seen feed u) u ∧
      f.applicable.allows r.covered=true ∧ d.proof.responsible.allows r.responsible=true ∧
      assess f (given (seen feed u)) (given (documented t (seen feed u)))
        r.covered r.responsible=r := by
  unfold answers
  dsimp only
  split
  · next h =>
    simp only [Bool.and_eq_true,ready_iff] at h
    constructor
    · intro k
      obtain ⟨a,m,n⟩ := Dogma.Joint.collect.mp k
      obtain ⟨b,j,rfl⟩ := List.mem_map.mp n
      exact ⟨h.1,h.2,(Evidence.option_iff ..).mp m,(Evidence.option_iff ..).mp j,rfl⟩
    · rintro ⟨_,_,a,b,e⟩
      exact Dogma.Joint.collect.mpr ⟨_,(Evidence.option_iff ..).mpr a,
        List.mem_map.mpr ⟨_,(Evidence.option_iff ..).mpr b,e⟩⟩
  · next h =>
    simp only [Bool.and_eq_true,ready_iff] at h
    exact iff_of_false (by simp) (fun p => h ⟨p.1,p.2.1⟩)

theorem possible_iff (d f feed u t) :
    (∃ r, r∈answers d f feed u t) ↔ u.through t=true ∧ Fit d f (seen feed u) u := by
  constructor
  · rintro ⟨r,h⟩
    have k := (member ..).mp h
    exact ⟨k.1,k.2.1⟩
  · rintro ⟨c,h⟩
    obtain ⟨a,m⟩ := witness _ h.1.2.2.2
    obtain ⟨b,n⟩ := witness _ h.1.2.2.1
    exact ⟨assess f _ _ a b,(member ..).mpr ⟨c,h,m,n,rfl⟩⟩




def Allowed (d : Insurance.File) (f : Claim) (feed : List Tranche) (u t : Moment)
    (r : Result) :=
  let xs := seen feed u
  let ok := r.covered && r.responsible
  u.through t=true ∧ Fit d f xs u ∧ f.applicable.allows r.covered=true ∧
  d.proof.responsible.allows r.responsible=true ∧
  Dogma.Received f.duty u (xs.map Tranche.receipt) r.received ∧
  Dogma.Received f.duty u ((documented t xs).map Tranche.receipt) r.proved ∧
  Balances f.right.b.units (if ok then r.received else 0) r.actual ∧
  Balances f.right.b.units (if ok then r.proved else 0) r.supported ∧
  r.original={f.right with b:={f.right.b with units:=r.actual.openAmount}} ∧
  r.insurer={f.right with b:={f.right.b with creditor:=f.insurer,units:=r.actual.credited}}

theorem received {f : Claim} {u : Moment} {xs : List Tranche}
    (rows : ∀ x∈xs, Liability.Received f x ∧ x.receipt.time.through u=true) (n) :
    Dogma.Received f.duty u (xs.map Tranche.receipt) n ↔ given xs=n := by
  have k : Dogma.Received f.duty u (xs.map Tranche.receipt) (given xs) := by
    induction xs with
    | nil => exact .start
    | cons x xs ih =>
      have h := rows x (by simp)
      exact .includeEvent (ih (fun y m => rows y (List.mem_cons_of_mem _ m))) h.2 h.1.2.1
  rw [← received_iff, (received_iff ..).mpr k]

theorem answers_iff (d f feed u t r) :
    r∈answers d f feed u t ↔ Allowed d f feed u t r := by
  rw [member]
  unfold Allowed
  dsimp only
  refine and_congr_right fun _ => and_congr_right fun h => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  have q := h.2.2.2.2
  have z := fun x (m : x ∈ documented t (seen feed u)) => q x (List.mem_filter.mp m).1
  rw [received q,received z,←settle_iff,←settle_iff]
  cases r
  dsimp only at *
  simp only [assess, Result.mk.injEq, true_and, reduced, acquire]
  constructor
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem invariant {xs ys} (h : Together xs ys) (d f u t) :
    answers d f xs u t=answers d f ys u t ∧ Perm (proofs xs u t) (proofs ys u t) := by
  have p := onCut h u
  have k : Perm (documented t (seen xs u)) (documented t (seen ys u)) := p.1.filter _
  have e : ready d f (seen xs u) u = ready d f (seen ys u) u := by
    have v := (ready_iff d f _ u).trans ((fits p ..).trans (ready_iff ..).symm)
    cases a : ready d f (seen xs u) u <;> cases b : ready d f (seen ys u) u <;> simp_all
  exact ⟨by simp only [answers,e,p.1.cash,k.cash], k.map _⟩

theorem limits {d f feed u t r} (h : r∈answers d f feed u t) :
    r.proved ≤ r.received ∧ r.received ≤ f.duty.units ∧
    r.supported.credited ≤ r.actual.credited ∧
    r.actual.credited + r.original.b.units=f.right.b.units ∧
    r.insurer.b.units=r.actual.credited ∧
    (r.actual.credited=r.received ↔ r.received=0 ∨
      (r.covered=true ∧ r.responsible=true ∧ r.received ≤ f.right.b.units)) ∧
    (r.actual.credited>0 ↔ r.covered=true ∧ r.responsible=true ∧
      0<r.received ∧ 0<f.right.b.units) := by
  obtain ⟨_,v,_,_,z⟩ := (member ..).mp h
  have q := documented_le t (seen feed u)
  rw [←z]
  refine ⟨q,v.2.2.2.1,?_⟩
  cases r.covered <;> cases r.responsible <;> simp [assess,settle,reduced,acquire] <;> omega


theorem additive_iff (n x y : Nat) :
    min n x + min n y = min n (x+y) ↔
      n=0 ∨ x=0 ∨ y=0 ∨ x+y≤n := by omega



theorem range_iff (n x y i : Nat) :
    (∃ j, i≤x ∧ j≤y ∧ i+j=min n (x+y)) ↔
      min n (x+y)-y ≤ i ∧ i ≤ min n x := by
  constructor
  · rintro ⟨j,h,k,l⟩; omega
  · intro h; exact ⟨min n (x+y)-i,by omega⟩

theorem unique_iff (n x y : Nat) :
    min n (x+y)-y = min n x ↔ n=0 ∨ x=0 ∨ y=0 ∨ x+y≤n := by omega



theorem laterProof {d f feed u t r} (h : r∈answers d f feed u t)
    (t' : Moment) (later : u.through t'=true) :
    ∃ s∈answers d f feed u t', s.covered=r.covered ∧ s.responsible=r.responsible ∧
      s.received=r.received ∧ s.actual=r.actual ∧ s.original=r.original ∧ s.insurer=r.insurer := by
  obtain ⟨_,v,a,b,z⟩ := (member ..).mp h
  refine ⟨assess f _ _ r.covered r.responsible,(member ..).mpr ⟨later,v,a,b,rfl⟩,rfl,rfl,?_⟩
  rw [←z]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem fullyProved {d f feed u t r} (h : r∈answers d f feed u t)
    (k : ∀ x∈seen feed u, x.known.through t=true) :
    r.proved=r.received ∧ r.supported=r.actual := by
  obtain ⟨_,_,_,_,z⟩ := (member ..).mp h
  rw [←z,afterAll k]; exact ⟨rfl,rfl⟩




theorem course_iff {d f feed u t r} (h : r∈answers d f feed u t)
    (k : ∀ x∈seen feed u, x.known.through t=true) (n : Nat) :
    (∃ rows, Course f t (r.covered && r.responsible) f.right.b.units
      (seen feed u) rows ∧ total rows=n) ↔ r.actual.credited=n := by
  obtain ⟨_,v,_,_,z⟩ := (member ..).mp h
  have c (rows : List Row) := course v.1.1.2.1 (r.covered && r.responsible) f.right.b.units
    (seen feed u) rows (fun x m => ⟨(v.2.2.2.2 x m).1,k x m⟩)
  have eq : total (ledger f (r.covered && r.responsible) f.right.b.units (seen feed u)) =
      r.actual.credited := by
    rw [count_all,←z]
    cases r.covered <;> cases r.responsible <;> simp [assess,settle]
  constructor
  · rintro ⟨rows,w,rfl⟩
    rw [←(c _).mpr w,eq]
  · intro e; exact ⟨_,(c _).mp rfl,eq.trans e⟩



theorem former_iff (d f feed u p) :
    p∈(Insurance.review d f feed u).accounts ↔
      Many.Distinct (times (seen feed u)) ∧
      ∃ r∈answers d f feed u u, compute f (seen feed u) u r.covered r.responsible=p := by
  change p∈pairs d f (seen feed u) u ↔ _
  rw [belongs,basis_iff]
  constructor
  · rintro ⟨⟨h,k⟩,a,b,c⟩
    exact ⟨k,assess f _ _ p.covered p.responsible,(member ..).mpr
      ⟨by simp [Moment.through_iff],h,a,b,rfl⟩,c⟩
  · rintro ⟨k,r,m,rfl⟩
    obtain ⟨_,h,a,b,_⟩ := (member ..).mp m
    exact ⟨⟨h,k⟩,a,b,rfl⟩

private theorem prefixCash (t xs) :
    given (known t xs) ≤ given (documented t xs) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold documented at *
    cases k : x.known.through t <;> simp [known,List.filter,k,given] <;> omega



theorem comparison {d f feed u r} (h : r∈answers d f feed u u) :
    let xs := seen feed u
    let p := compute f xs u r.covered r.responsible
    (p∈(Insurance.review d f feed u).accounts ↔ Many.Distinct (times xs)) ∧
    total p.conditional=r.actual.credited ∧ total p.confirmed≤r.supported.credited ∧
    (total p.confirmed=r.supported.credited ↔
      r.covered=false ∨ r.responsible=false ∨ f.right.b.units≤given (known u xs) ∨
      given (known u xs)=r.proved) := by
  obtain ⟨_,_,_,_,z⟩ := (member ..).mp h
  have l := prefixCash u (seen feed u)
  refine ⟨⟨fun w => ((former_iff ..).mp w).1,fun k =>
    (former_iff ..).mpr ⟨k,r,h,rfl⟩⟩,?_⟩
  rw [←z]
  cases r.covered <;> cases r.responsible <;>
    simp [compute,count_all,assess,settle] <;> omega



theorem atOnce {xs : List Tranche} {date : Moment}
    (same : ∀ x∈xs, x.receipt.time=date) (u : Moment) :
    seen xs u = if date.through u then xs else [] := by
  induction xs with
  | nil => simp [seen]
  | cons x xs ih =>
    have tail := ih (fun y m => same y (List.mem_cons_of_mem _ m))
    unfold seen at *
    simp only [List.filter,same x (by simp),tail]
    cases date.through u <;> rfl




theorem rights_iff (d f feed u t old new k) :
    (∃ r∈answers d f feed u t, r.covered=true ∧ r.responsible=true ∧
      r.original=old ∧ r.insurer=new ∧ r.supported.credited=k) ↔
    u.through t=true ∧ Fit d f (seen feed u) u ∧
    f.applicable.allows true=true ∧ d.proof.responsible.allows true=true ∧
    old=reduced f (f.right.b.units-given (seen feed u)) ∧
    new=acquire f (min f.right.b.units (given (seen feed u))) ∧
    k=min f.right.b.units (given (documented t (seen feed u))) := by
  constructor
  · rintro ⟨r,m,a,b,rfl,rfl,rfl⟩
    obtain ⟨c,h,i,j,z⟩ := (member ..).mp m
    simp only [a,b] at i j z
    rw [←z]
    exact ⟨c,h,i,j,rfl,rfl,rfl⟩
  · rintro ⟨c,h,i,j,rfl,rfl,rfl⟩
    exact ⟨assess f _ _ true true,(member ..).mpr ⟨c,h,i,j,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩



theorem two_iff {d f x y u t r} (h : r∈answers d f [x,y] u t)
    (hx : x.receipt.time=u) (hy : y.receipt.time=u)
    (a : r.covered=true) (b : r.responsible=true) :
    let n := f.right.b.units
    let i := x.receipt.what.units
    let j := y.receipt.what.units
    r.insurer.b.units=min n (i+j) ∧ r.original.b.units=n-(i+j) ∧
    (min n i + min n j=r.insurer.b.units ↔ n=0 ∨ i+j≤n) := by
  obtain ⟨_,v,_,_,z⟩ := (member ..).mp h
  have cut : seen [x,y] u=[x,y] := by
    have e : u.through u=true := by simp [Moment.through_iff]
    simp [seen,List.filter,hx,hy,e]
  rw [cut] at v z
  have m := (v.2.2.2.2 x (by simp)).1.2.1.2.2.2
  have k := (v.2.2.2.2 y (by simp)).1.2.1.2.2.2
  rw [a,b] at z
  rw [←z]
  simp only [assess,settle,acquire,reduced,Bool.and_self,if_true,given,Nat.add_zero]
  exact ⟨True.intro,True.intro,by rw [additive_iff]; omega⟩



theorem sameReceipts {d f xs ys u t t' r s}
    (a : r∈answers d f xs u t) (b : s∈answers d f ys u t')
    (eq : (seen xs u).map Tranche.receipt=(seen ys u).map Tranche.receipt)
    (i : r.covered=s.covered) (j : r.responsible=s.responsible) :
    r.received=s.received ∧ r.actual=s.actual ∧ r.original=s.original ∧ r.insurer=s.insurer := by
  obtain ⟨_,v,_,_,hr⟩ := (member ..).mp a
  obtain ⟨_,w,_,_,hs⟩ := (member ..).mp b
  have k : given (seen xs u)=given (seen ys u) := by
    apply (received v.2.2.2.2 _).mp
    rw [eq]
    exact (received w.2.2.2.2 _).mpr rfl
  rw [←hr,←hs,i,j,k]
  exact ⟨rfl,rfl,rfl,rfl⟩




theorem changeAt_iff {d f feed u t r x} (h : r∈answers d f feed u t)
    (m : x∈seen feed u) (n : Nat) (positive : 0<n) (s : Share) :
    change (reduced f n) (eventAt f x n) t true=some s ↔
      x.known.through t=true ∧ s=partAt f x n := by
  have v := ((member ..).mp h).2.1
  have row (k : x.known.through t=true) :
      partAt f x n=s ↔ Change (reduced f n) (eventAt f x n) t true s := by
    simpa [record,Entry,positive] using
      (amount v.1.1.2.1 (v.2.2.2.2 x m).1 k true n ⟨x.uid,x.receipt,some s⟩)
  rw [change_iff]
  constructor
  · intro a
    obtain ⟨date,knownAt,_,k⟩ := a.1
    change some x.known=some date at knownAt
    cases knownAt
    exact ⟨k,((row k).mpr a).symm⟩
  · rintro ⟨k,b⟩
    exact (row k).mp b.symm

theorem statutory (f : Claim) (x : Tranche) (n : Nat) :
    (eventAt f x n).cause =
      .expense (.insurance f.loss ⟨x.event,(reduced f n).b,allocate f x⟩ f.liable)
        ⟨x.uid,allocate f x,x.receipt.what.units⟩ ∧
    (partAt f x n).atDate=x.receipt.time ∧
    (partAt f x n).acquired.terms=f.right.terms ∧
    (partAt f x n).acquired.b.basis=f.right.b.basis ∧
    (∀ c, (eventAt f x n).cause≠.agreement c) :=
  ⟨rfl,rfl,rfl,rfl,fun _ => nofun⟩

end Dogma.Cession.Policy.Insurance.Batch

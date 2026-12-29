import Dogma.FutureIdentityTransfer
import Dogma.CessionPriority


set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Dogma.Cession.Prospect.Individual
open Named.General.Sums


def Clear (w : Clause) (j : Book) :=
  w.scope = .existing → ∀ y, Eligible .inclusive w j y → y.born ≠ w.terms.agreed

private theorem separate (w j x) (e : x.born ≠ w.terms.agreed) :
    Only .inclusive w j x ↔ Only .strict w j x ∧ Clear w j := by
  have strip (y) (h : Eligible .inclusive w j y)
      (ne : w.scope = .existing → y.born ≠ w.terms.agreed) : Eligible .strict w j y := by
    obtain ⟨m,t,f,a,r⟩ := h
    exact ⟨m,t,f,fun k => .inl ((a k).resolve_right (fun p => ne k p.2)),r⟩
  have widen (y) (h : Eligible .strict w j y) : Eligible .inclusive w j y := by
    obtain ⟨m,t,f,a,r⟩ := h
    exact ⟨m,t,f,fun k => .inl ((a k).resolve_right (by simp)),r⟩
  constructor
  · rintro ⟨i,h⟩
    exact ⟨⟨strip _ i (fun _ => e),fun y k => h y (widen y k)⟩,fun _ y k => h y k ▸ e⟩
  rintro ⟨⟨i,h⟩,clear⟩
  exact ⟨widen _ i,fun y k => h y (strip y k (fun a => clear a y k))⟩

theorem boundary (w m j x cut seen ok n u) (e : x.born ≠ w.terms.agreed) :
    assign .inclusive m w j x cut seen ok n = some u ↔
    assign .strict m w j x cut seen ok n = some u ∧ Clear w (earlierCash w j) ∧ Clear w j := by
  have same : timing .inclusive w x = timing .strict w x := by
    rcases Moment.total x.born w.terms.agreed with h | h | h
    · cases k : w.stage <;> simp [timing,k,compatible,Moment.through,h]
    · contradiction
    cases k : w.stage <;> simp [timing,k,compatible,Moment.through,e,h]
  simp only [assign_iff,Identified,Frame,same,separate _ _ _ e]
  exact ⟨fun ⟨d,⟨a,k,⟨y,r⟩,z,s⟩,l⟩ => ⟨⟨d,⟨a,k,y,z⟩,l⟩,r,s⟩,
    fun ⟨⟨d,⟨a,k,y,z⟩,l⟩,r,s⟩ => ⟨d,⟨a,k,⟨y,r⟩,z,s⟩,l⟩⟩

theorem strictTie (w m j x cut seen ok n) (e : x.born = w.terms.agreed) :
    assign .strict m w j x cut seen ok n = none := by
  cases h : assign .strict m w j x cut seen ok n with
  | none => rfl
  | some u =>
    have k := ((assign_iff ..).mp h).2.1.1.2.1
    cases q : w.stage <;> simp [timing,q,compatible,e,Moment.earlier] at k

open Factory (Period Contract Price bill)
def scopeOf : Period → Scope
  | .existing => .existing
  | .future => .future
  | .both => .both


def sale (p : Period) (a : Agreement) (d : Description) (r : Price) (t : Moment) : Clause :=
  ⟨a,Factory.describe d r,.one,.nominal,t,.transfer,scopeOf p,.original⟩

def ledger (xs : List Contract) (c : Bool) : Book := ⟨xs.map bill,[],c⟩

theorem saleScope (p a d r t e) :
    allows .inclusive (sale p a d r t) (bill e) = Factory.included a e p := by
  cases p <;> simp [allows,sale,scopeOf,admitted,Factory.included,bill]

theorem sales (p a d r t xs c) :
    domain .inclusive (sale p a d r t) (ledger xs c) = stock (Factory.basket a p xs) t := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    unfold domain ledger Factory.basket stock at *
    change ((List.map bill (e::xs)).filter (fun x => x.born.through t)).filter
      (allows .inclusive (sale p a d r t)) = _
    have born : (bill e).born = e.time := rfl
    cases k : Factory.included a e p <;> cases h : e.time.through t <;>
      simp [List.filter_cons,saleScope,k,born,h] at ih ⊢ <;> exact ih

theorem sameSelection (p a d r t xs c x seen) :
    identifies .inclusive .described (sale p a d r t) (ledger xs c) x = true ↔
      Selected (Factory.describe d r) (stock (Factory.basket a p xs) t) x .one t seen := by
  let w := sale p a d r t
  have e : earlierCash w (ledger xs c) = ledger xs c := rfl
  have all (ys : List Sale) : ys.filter (candidate w (ledger xs c)) = ys := by
    induction ys with
    | nil => rfl
    | cons z zs ih =>
      have k : candidate w (ledger xs c) z = true := rfl
      simp [List.filter_cons,k,ih]
  change identifies .inclusive .described w (ledger xs c) x = true ↔ _
  simp only [identifies,e,Bool.and_eq_true,stipulated_iff,Warrant,decide_eq_true_eq,
    finalists,all,one_iff]
  dsimp only [w]
  rw [sales]
  simp [selected,sale,showAs]

private theorem keyed (xs : List Contract) (t : Moment) (h : Factory.Correct (Factory.byDate xs t)) :
    Many.Distinct ((stock (xs.map bill) t).map pair) := by
  have eq : stock (xs.map bill) t = (Factory.byDate xs t).map bill := by
    clear h
    induction xs with
    | nil => rfl
    | cons e xs ih =>
      unfold stock Factory.byDate at *
      have k : (bill e).born = e.time := rfl
      cases l : e.time.through t <;> simp [List.filter_cons,k,l,ih]
  rw [eq]
  have key := h.2
  clear h eq
  generalize Factory.byDate xs t = ys at *
  induction ys with
  | nil => exact .nil
  | cons e es ih =>
    cases key with | cons ne more =>
      refine .cons (fun q => ?_) (ih more)
      obtain ⟨y,m,g⟩ := List.mem_map.mp q
      obtain ⟨z,j,rfl⟩ := List.mem_map.mp m
      exact ne (List.mem_map.mpr ⟨z,j,congrArg Prod.fst g⟩)

private theorem saleCheck (p a d r t xs c x seen) (h : Factory.Correct (Factory.byDate xs t)) :
    check .inclusive .described (sale p a d r t) (ledger xs c) x t = true ↔
      c = true ∧ d.seller = a.seller ∧
      Selected (Factory.describe d r) (stock (Factory.basket a p xs) t) x .one t seen := by
  have seller : (Factory.describe d r).seller = d.seller := by
    cases r <;> simp [Factory.describe]; split <;> rfl
  rw [← sameSelection _ _ _ _ _ _ c]
  have reg : posted (sale p a d r t) (ledger xs c) t = true := rfl
  simp only [check,Bool.and_eq_true,Many.distinct_iff,beq_iff_eq,reg]
  have order : timing .inclusive (sale p a d r t) x = true := rfl
  have time : t.through t = true := by simp [Moment.through]
  have keyedS : Many.Distinct ((stock (ledger xs c).claims t).map pair) := keyed _ _ h
  simp only [order,keyedS,true_and,and_true,and_assoc]
  simp only [sale,ledger,compared,seller,time,true_and,eq_self_iff_true]
  rw [show a.seller = d.seller ↔ d.seller = a.seller from eq_comm]

theorem factory_iff (p a d r xs x cut seen ok c u t)
    (dt : whenAt a (bill x) x.time = some t) :
    Factory.acquireIn p a d xs x r .one cut seen ok c = some u ↔
    x ∈ xs ∧ Factory.Correct (Factory.byDate xs t) ∧ Factory.Comparable a p d r xs t x ∧
      assign .inclusive .described (sale p a d r t) (ledger xs c) (bill x)
        cut seen ok x.what.price = some u := by
  rw [Factory.acquisitionIn,onDate _ _ (sale p a d r t) _ (bill x) _ _ _ _ _ t dt]
  constructor
  · rintro ⟨i,_,s,k,h,eq,complete,cs,owner,chosen,pass,origin,acq⟩
    cases Option.some.inj (k.symm.trans dt)
    exact ⟨i,h,eq,(saleCheck _ _ _ _ _ _ _ _ seen h).mpr ⟨complete,owner,chosen⟩,
      cs,by simp [ledger],⟨rfl,_,rfl⟩,pass,origin,acq⟩
  rintro ⟨i,h,eq,chk,cs,_,_,pass,origin,acq⟩
  obtain ⟨complete,owner,chosen⟩ := (saleCheck _ _ _ _ _ _ _ _ seen h).mp chk
  have inside : bill x ∈ domain .inclusive (sale p a d r t) (ledger xs c) := by
    rw [sales]
    exact (oneName chosen).1
  have incl := (List.mem_filter.mp inside).2
  rw [saleScope] at incl
  exact ⟨i,incl,t,dt,h,eq,complete,cs,owner,chosen,pass,origin,acq⟩

theorem clearSales (p a d r t xs c) (date : a.agreed.through t = true) :
    Clear (sale p a d r t) (ledger xs c) ↔
    (p = .existing → ∀ y ∈ xs, y.time = a.agreed → ¬ Within (Factory.describe d r) (bill y)) := by
  cases p with
  | future | both => simp [Clear,sale,scopeOf]
  | existing =>
    constructor
    · intro h _ y i e matchY
      apply h rfl (bill y) _ e
      exact ⟨List.mem_map.mpr ⟨y,i,rfl⟩,by change y.time.through t = true; rw [e]; exact date,
        by simp [sale,scopeOf],fun _ => .inr ⟨rfl,e⟩,.inl rfl,matchY⟩
    intro h _ y f
    obtain ⟨mem,_,_,_,_,g⟩ := f
    obtain ⟨z,i,rfl⟩ := List.mem_map.mp mem
    exact fun e => h rfl z i e g



theorem compareOld (p a d r xs x cut seen ok c u t)
    (dt : whenAt a (bill x) x.time = some t) (away : x.time ≠ a.agreed)
    (mem : x ∈ xs) (good : Factory.Correct (Factory.byDate xs t))
    (unit : Factory.Comparable a p d r xs t x) :
    Factory.acquireIn p a d xs x r .one cut seen ok c = some u ↔
      run (sale p a d r t) (ledger xs c) (bill x) cut seen ok .money x.what.price = some u ∧
      (p = .existing → ∀ y ∈ xs, y.time = a.agreed → ¬ Within (Factory.describe d r) (bill y)) := by
  have date := ((available_iff a (bill x) x.time t).mp (by simp [dt,Option.any,Moment.through])).2.2.1
  rw [factory_iff _ _ _ _ _ _ _ _ _ _ _ _ dt,
    boundary (sale p a d r t) _ _ (bill x) _ _ _ _ _ away,
    legacy (sale p a d r t) _ _ _ _ _ _ rfl]
  have e : earlierCash (sale p a d r t) (ledger xs c) = ledger xs c := rfl
  simp only [mem,good,unit,true_and,e,clearSales _ _ _ _ _ _ _ date,and_self]




theorem priority (b m w j x cut seen u b' m' w' z)
    (left : assign b m w j x cut seen true x.right.b.units = some u)
    (right : assign b' m' w' j x cut seen true x.right.b.units = some z)
    (docs : w.terms.id ≠ w'.terms.id) (people : w.terms.buyer ≠ w'.terms.buyer) :
    let p := move w.terms x u.acquired.date
    let q := move w'.terms x z.acquired.date
    (Priority.winner [p,q] = some p ↔ u.acquired.date.earlier z.acquired.date = true) ∧
    (u.acquired.date = z.acquired.date → p ∉ Priority.first [p,q] ∧ q ∉ Priority.first [p,q]) := by
  let p := move w.terms x u.acquired.date
  let q := move w'.terms x z.acquired.date
  obtain ⟨_,_,_,l,s,d,f⟩ := ((assign_iff ..).mp left).2.2.2.2.2.1.2.2.1
  obtain ⟨_,_,_,r,e,g,_⟩ := ((assign_iff ..).mp right).2.2.2.2.2.1.2.2.1
  have diff : p ≠ q := fun h => docs (congrArg Move.id h)
  have rel : Warranty.rivals p q = true :=
    (Priority.common ..).mpr ⟨docs,rfl,rfl,l.symm.trans r,rfl,people,s,e,f,d.symm,g.symm⟩
  have order := Priority.former p q diff
  have two : p.next ≠ q.next := people
  simp only [Warranty.matched,rel,Bool.true_and,two,and_true] at order
  exact ⟨(Priority.wins _ _).trans ⟨fun h => order.mpr ⟨h,two⟩,fun h => (order.mp h).1⟩,
    fun e => Priority.tied p q diff e⟩

end Dogma.Cession.Prospect.Individual

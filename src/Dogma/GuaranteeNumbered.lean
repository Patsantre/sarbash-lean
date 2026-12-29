import Dogma.GuaranteeSeparate



set_option autoImplicit false
namespace Dogma.Guarantee.Review.Numbered
open Guarantee.Call

def every (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && every p n

theorem every_iff (p n) : every p n=true ↔ ∀ i, i<n → p i=true := by
  induction n with
  | zero => exact ⟨fun _ _ h => False.elim (Nat.not_lt_zero _ h),fun _ => rfl⟩
  | succ n ih =>
    rw [every,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨a,b⟩ i h
      by_cases v : i=n
      · rw [v];exact a
      exact b i (by omega)
    · intro h
      exact ⟨h n (by omega),fun i r => h i (by omega)⟩

def belongs (v : Source) (f : Request) (k : Key) (a : Appearance) :=
  selected v f a && a.exhibit==k

def entries (x : Inquiry) (v : Source) (f : Request) (k : Key) :=
  x.stamps.filter (belongs v f k)

def size (x : Inquiry) (v : Source) (f : Request) (k : Key) :=
  match v with
  | .demand => (f.main.annexes.filter (fun (a : Annexure) => a.kind==k)).length
  | .issued => (x.terms.required.filter (fun (a : Bundle.Need) => a.kind==k)).length

def seen (x : Inquiry) (v : Source) (f : Request) (k : Key) :=
  let m := entries x v f k
  let n := size x v f k
  decide (0<n) && EventKeys.distinct (m.map (·.slot)) &&
    m.all (fun a => decide (a.slot<n) && sound x.since a && decide (a.dated≤lastDate x f v)) &&
    every (fun i => m.any (fun a => a.slot==i)) n

def Record (x : Inquiry) (v : Source) (f : Request) (k : Key) :=
  let n := size x v f k
  0<n ∧ EventKeys.Unique ((entries x v f k).map (·.slot)) ∧
    (∀ a ∈ x.stamps, selected v f a=true → a.exhibit=k →
      a.slot<n ∧ sound x.since a=true ∧ a.dated≤lastDate x f v) ∧
    ∀ i, i<n → ∃ a ∈ x.stamps, selected v f a=true ∧ a.exhibit=k ∧ a.slot=i

theorem seen_iff (x v f k) : seen x v f k=true ↔ Record x v f k := by
  simp only [seen,Record,Bool.and_eq_true,decide_eq_true_eq,EventKeys.distinct_iff,every_iff,
    List.all_eq_true,List.any_eq_true,entries,List.mem_filter,belongs,beq_iff_eq,
    and_assoc,and_imp]

theorem individual (x v f k) (p : Record x v f k) (i) (h : i<size x v f k) :
    ∃ a ∈ x.stamps, selected v f a=true ∧ a.exhibit=k ∧ a.slot=i ∧
      a.form=true ∧ a.contents=true ∧ a.particulars=true ∧
      a.dated≤lastDate x f v ∧ ∀ d, x.since=some d → d≤a.dated := by
  obtain ⟨a,m,l,u,s⟩ := p.2.2.2 i h
  obtain ⟨_,b,w⟩ := p.2.2.1 a m l u
  refine ⟨a,m,l,u,s,?_⟩
  cases e : x.since <;> simp [sound,e,Option.all,and_assoc] at b ⊢ <;> exact ⟨b.1,b.2.1,by simp_all⟩

def inspect (x : Inquiry) (f : Request) (v : Source) :=
  paperwork x.base x.terms f && Bundle.covers x.terms.required f.main.annexes &&
  x.linked==x.base.secured && f.subject==x.base.object &&
  decide (0<f.requested) && decide (f.requested≤x.payable) && x.limit==x.base.last &&
  submitted x.base x.terms f x.filed &&
  Settlement.resolve silent x.filed.day x.base.quantity==some x.payable &&
  x.exhibits.all (seen x v f)

def Inspected (x : Inquiry) (f : Request) (v : Source) :=
  paperwork x.base x.terms f=true ∧ Bundle.Fits x.terms.required f.main.annexes ∧
  x.linked=x.base.secured ∧ f.subject=x.base.object ∧ 0<f.requested ∧ f.requested≤x.payable ∧
  x.limit=x.base.last ∧ submitted x.base x.terms f x.filed=true ∧
  Settlement.Calculates silent x.filed.day x.base.quantity x.payable ∧
  ∀ k ∈ x.exhibits, Record x v f k

theorem inspect_iff (x f v) : inspect x f v=true ↔ Inspected x f v := by
  simp [inspect,Inspected,Bundle.covers_iff,Settlement.calculates,List.all_eq_true,seen_iff,and_assoc]

def allPapers (x : Inquiry) (f : Request) :=
  f.main.annexes.all fun a => a.conforms==some true && seen x .demand f a.kind

theorem all_iff (x f) : allPapers x f=true ↔
    ∀ a ∈ f.main.annexes, a.conforms=some true ∧ Record x .demand f a.kind := by
  simp [allPapers,List.all_eq_true,seen_iff]

end Dogma.Guarantee.Review.Numbered

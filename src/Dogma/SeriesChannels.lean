import Dogma.SeriesEvery
set_option autoImplicit false
namespace Dogma.Repeat.Common.Series.Dates.Calendar
open Life Life.Ledger Revision Integrated

inductive Scope where
  | everySource
  | costsOnly
  deriving Repr, DecidableEq

def allowedScope (v : Scope) (i : Input) :=
  v== .everySource || i.offers.all fun u => decide (u.item.source ∈ i.file.costs.map Pair.Cost.source)

def Scoped (v : Scope) (i : Input) :=
  v=.costsOnly → ∀ u ∈ i.offers, u.item.source ∈ i.file.costs.map Pair.Cost.source

theorem scoped_iff (v i) : allowedScope v i=true ↔ Scoped v i := by
  cases v <;> simp [allowedScope,Scoped,List.all_eq_true]

theorem sinceFirst (i : Input) (v : Valid i) (s : Scoped .costsOnly i) :
    ∀ u ∈ i.offers, i.first≤u.since ∧ u.since≤last i := by
  intro u h
  obtain ⟨a,e,b,c,d⟩ := v.2.2.2.2 u h
  have m := v.2.2.1 _ b (by rw [c];exact s rfl _ h)
  exact ⟨Nat.le_trans m d,a⟩



def meets (p : Option Path) (t : List Page) :=
  match p with
  | none => true
  | some q => t.all fun a => decide (q ∈ a.2.available)

def CanUse (i : Input) (p : Option Path) (t : List Page) :=
  ∀ q, p=some q → ∀ a ∈ t, ∀ x ∈ a.2.course, Available i.file x q

theorem everyNight (i t) (v : Valid i) (h : Coherent i (dates i) t) (a : Page) (m : a ∈ t) :
    a.2.course≠[] ∧
      ∀ p, p ∈ a.2.available ↔ ∀ x ∈ a.2.course, Available i.file x p := by
  obtain ⟨d,q,b⟩ := (whole _ _ v ((all_iff ..).mpr h)).2.1 _ m
  obtain ⟨n,_,_,ok⟩ := Public.noEmpty _ _ _ _ q _ b
  refine ⟨n,?_⟩
  intro p
  rw [ok]
  simp only [Available,picked,present]
  split <;> rfl

theorem meets_iff (i t) (v : Valid i) (h : Coherent i (dates i) t) (p) :
    meets p t=true ↔ CanUse i p t := by
  cases p with
  | none => simp [CanUse,meets]
  | some q =>
    simp only [CanUse,Option.some.injEq,forall_eq',meets,List.all_eq_true,decide_eq_true_eq]
    apply forall_congr';intro a
    apply forall_congr';intro m
    exact (everyNight i t v h a m).2 q

theorem earlier (i t p) (v : Valid i) (h : Coherent i (dates i) t)
    (u w : Page) (a : u ∈ t) (b : w ∈ t) (lt : u.1<w.1)
    (ok : p ∈ w.2.available) : p ∈ u.2.available := by
  have wholeCase := whole _ _ v ((all_iff ..).mpr h)
  have rel := (carries_iff ..).mp (wholeCase.2.2 u a w b lt)
  rw [(everyNight _ _ v h u a).2]
  have later := ((everyNight _ _ v h w b).2 _).mp ok
  intro x m
  obtain ⟨y,mem,_,_,_,_,_,rights,pick,_⟩ := rel x m
  obtain ⟨k,g⟩ := later y mem
  exact ⟨fun q ch => k q (pick q ch),by rw [rights];exact g⟩

theorem sameDay {i t ds} (h : Coherent i ds t) (p q : Page)
    (a : p ∈ t) (b : q ∈ t) (k : p.1=q.1) : p=q := by
  induction h with
  | nil => contradiction
  | cons _ _ order _ ih =>
    rcases List.mem_cons.mp a with rfl|ha <;> rcases List.mem_cons.mp b with rfl|hb
    · rfl
    · have t := (order _ hb).1
      exact False.elim ((Nat.ne_of_lt t) k)
    · have t := (order _ ha).1
      exact False.elim ((Nat.ne_of_lt t) k.symm)
    exact ih ha hb

theorem finalChoice (i t v p) (ok : Valid i) (h : Coherent i (dates i) t)
    (lastPage : (last i,v) ∈ t) :
    meets (some p) t=true ↔ p ∈ v.available := by
  simp only [meets,List.all_eq_true,decide_eq_true_eq]
  constructor
  · exact fun g => g _ lastPage
  intro g a m
  have b := ((whole _ _ ok ((all_iff ..).mpr h)).1 a.1).mp ⟨a.2,m⟩
  rcases Nat.lt_or_eq_of_le b.2 with lt|eq
  · exact earlier i t p ok h a _ m lastPage lt g
  rw [sameDay h _ _ m lastPage eq]
  exact g
end Dogma.Repeat.Common.Series.Dates.Calendar

import MixEBase
set_option autoImplicit false
namespace Mixed.E
open Life Life.Model Life.Ledger

def Extends (b v : Book) : Prop :=
  v.terms = b.terms ∧ ∃ tail, v.entries = b.entries ++ tail

theorem run_extends {t : Terms} {q : Qualifier} {xs : List Event} {b v : Book}
    (h : run t q b xs = .ok v) : Extends b v :=
  ⟨run_terms h, (run_mono h).2⟩

theorem post_extends (b : Book) (e : Event) (f : Flow) :
    Extends b (b.post e f) := ⟨rfl,_,rfl⟩

theorem mem_last {α : Type} {x z : α} {xs : List α} (h : x ∈ xs ++ [z]) :
    x ∈ xs ∨ x = z := by
  induction xs with
  | nil => simpa using h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with rfl|r
    · exact Or.inl (List.mem_cons_self ..)
    exact (ih r).imp (List.mem_cons_of_mem _) id

theorem keep {b v : Book} (ext : Extends b v) {l : Line} (mem : l ∈ b.entries) :
    l ∈ v.entries := by
  obtain ⟨_,tail,eq⟩ := ext
  rw [eq]
  exact List.mem_append_of_mem_left _ mem

theorem keeps_paid {b v : Book} (ext : Extends b v) {i : EventId} {q : Path}
    (paid : Paid b i q) : Paid v i q := by
  obtain ⟨l,m,r⟩ := paid
  exact ⟨_,keep ext m,r⟩

theorem mono {b v : Book} (ext : Extends b v) (i : EventId) (k : Pool) :
    b.reimbursed i k ≤ v.reimbursed i k := by
  obtain ⟨_,tail,eq⟩ := ext
  simp only [Book.reimbursed,eq,total_append]
  exact Nat.le_add_right ..

theorem uniqueLine {b : Book} (one : Once b) {l : Line} (mem : l ∈ b.entries) :
    b.lookup l.event.id = some l ∧
    ∀ k, b.cost l.event.id k = value l k := by
  obtain ⟨left,right,eq⟩ := locate_line mem
  have bound := one l.event.id
  simp only [Book.ids,Book.events,eq,List.map_append,List.map_cons,occurrences_append,
    occurrences,ite_true] at bound
  have absent : occurrences l.event.id ((left.map Line.event).map Event.id) = 0 := by omega
  constructor
  · rw [Book.lookup,eq]
    clear bound eq
    induction left with
    | nil => simp [List.find?]
    | cons x xs ih =>
      simp only [List.map_cons,occurrences] at absent
      have ne : x.event.id ≠ l.event.id := by intro h; simp [h] at absent; omega
      simp [List.find?,show (x.event.id == l.event.id) = false from by simpa using ne,ih (by omega)]
  · intro k
    rw [Book.cost,eq,total_append,total,absent_cost _ _ left absent,
        absent_cost _ _ right (by omega)]
    cases k <;> simp [Line.cost,value]

theorem exactCost {b : Book} {i : Nat} {l : Line} (one : Once b) (hit : b.lookup i = some l)
    (k : Pool) : b.cost i k = value l k := by
  obtain ⟨m,rfl⟩ := Compare.D.findSource hit
  exact (uniqueLine one m).2 k

theorem inBook {b : Book} {i : EventId} {l : Line} (hit : b.lookup i = some l) :
    i ∈ b.ids := by
  obtain ⟨m,rfl⟩ := Compare.D.findSource hit
  exact List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,rfl⟩

theorem samePrior {b v : Book} (ext : Extends b v) {l : Line} (mem : l ∈ b.entries) :
    prior (slice v 0) l.event = prior (slice b 0) l.event := by
  have me : l.event ∈ b.events := List.mem_map.mpr ⟨_,mem,rfl⟩
  obtain ⟨term,tail,eq⟩ := ext
  have ev : v.events = b.events ++ tail.map Line.event := by
    rw [Book.events, eq, List.map_append]; rfl
  simp only [prior,slice,term,ev,History.mk.injEq,true_and]
  generalize b.events = es at me ⊢
  induction es with
  | nil => contradiction
  | cons e es ih =>
    by_cases h : e.id = l.event.id
    · simp [List.takeWhile,h]
    have r := (List.mem_cons.mp me).resolve_left (fun eq => h (congrArg Event.id eq.symm))
    simp [List.takeWhile,show (e.id != l.event.id) = true from by simpa using h,ih r]

theorem sameSource {b v : Book} (ext : Extends b v)
    (ob : Once b) (ov : Once v) {i : EventId} {p : Rules} {q : Path} {y d m : Nat}
    {l : Line} (hit : b.lookup i = some l) :
    Source p b i q y d m ↔ Source p v i q y d m := by
  obtain ⟨mem,rfl⟩ := Compare.D.findSource hit
  have hv := (uniqueLine ov (keep ext mem)).1
  have priorEq := samePrior ext mem
  simp [Source,(uniqueLine ob mem).1,hv,Background,priorEq,ext.1]

theorem source_up {b v : Book} (ext : Extends b v)
    (ob : Once b) (ov : Once v) {i : EventId} {p : Rules} {q : Path} {y d m : Nat}
    (src : Source p b i q y d m) : Source p v i q y d m :=
  (sameSource ext ob ov src.choose_spec.1).mp src

theorem source_unique {p : Rules} {b : Book} (bal : Balanced b.terms.principal b)
    {i : EventId} {q : Path} {x d m y e n : Nat}
    (a : Source p b i q x d m) (z : Source p b i q y e n) :
    x = y ∧ d = e ∧ m = n := by
  obtain ⟨l,h,_,ex⟩ := a
  obtain ⟨l',k,_,ez⟩ := z
  cases Option.some.inj (k.symm.trans h)
  have proof := expense_iff bal (Compare.D.findSource h).1 q
  obtain ⟨hx,h1⟩ := (proof _ _ _).mpr ex
  obtain ⟨hy,h2⟩ := (proof _ _ _).mpr ez
  exact ⟨Option.some.inj (hx.symm.trans hy),Prod.mk.inj (Except.ok.inj (h1.symm.trans h2))⟩

theorem noPay {b : Book} {i : EventId} {k : Pool}
    (none : ∀ q, Paid b i q → q.pool ≠ k) : b.reimbursed i k = 0 := by
  have zero : ∀ l ∈ b.entries, l.reimbursed i k = 0 := by
    intro l mem
    cases f : l.flow <;> simp only [Line.reimbursed,f] <;> try rfl
    split
    · rename_i eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact False.elim (none _ ⟨l,mem,_,_,f⟩ rfl)
    rfl
  unfold Book.reimbursed
  clear none
  generalize b.entries = ls at *
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [total,zero _ (List.mem_cons_self ..),ih (fun x m => zero _ (List.mem_cons_of_mem _ m)),
      Nat.zero_add]

theorem earlier {b v : Book} {p : Rules} {i : EventId} {q : Path} {l : Line}
    (ext : Extends b v) (sb : Sound b.terms.principal b) (sv : Sound v.terms.principal v)
    (hit : b.lookup i = some l) {c : Claim} (r : query p v i q = .ok c) :
    query p b i q = .ok { c with recovered := b.reimbursed i q.pool } ∧
    b.reimbursed i q.pool ≤ c.recovered := by
  obtain ⟨src,ag,le,si,sq,hr⟩ := (query_iff sv.balance).mp r
  have smaller := mono ext i q.pool
  exact ⟨(query_iff sb.balance).mpr ⟨(sameSource ext sb.once sv.once hit).mpr src,
    fun old paid => ag old (keeps_paid ext paid),Nat.le_trans smaller le,si,sq,rfl⟩,
    by rw [hr]; exact smaller⟩

end Mixed.E

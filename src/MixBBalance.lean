import MixBPost



set_option autoImplicit false
namespace Mixed.B
open Life Life.Model Life.Ledger

variable {t : Terms} {p : Rules} {b v z : Book} {e : Event} {f : Flow}
  {xs ys : List Event} {l : Line}

def returned (l : Line) : Nat :=
  match l.flow with
  | .reimbursement .. => l.amount
  | _ => 0

def internalAmount (t : Terms) (e : Event) : Nat :=
  match e.fact with
  | .paid _ y _ n => if y = t.creditor then 0 else n
  | _ => 0

def internalSum (t : Terms) (es : List Event) : Nat :=
  es.foldr (fun u s => internalAmount t u + s) 0

theorem internal_row (h : Posted t p b e f) :
    returned ⟨e,b.remaining,f⟩ = internalAmount t e := by
  cases he : e.fact <;> simp only [Posted,he] at h <;>
    try (subst f; simp [internalAmount,he,returned];done)
  case paid =>
    split at h
    · next dest =>
      obtain ⟨_,_,_,_,rfl⟩ := h
      simp [returned,internalAmount,he,dest]
    · next dest =>
      obtain ⟨_,_,_,_,rfl⟩ := h
      simp [returned,internalAmount,he,dest,Line.amount]
  case offsetApplied =>
    obtain ⟨_,_,rfl⟩ := h
    simp [returned,internalAmount,he]

theorem internal_turnover (ok : run t (qualify p) b xs = .ok v) :
    total returned v.entries = total returned b.entries + internalSum t xs := by
  induction xs generalizing b with
  | nil => cases Except.ok.inj ok; simp [internalSum]
  | cons e xs ih =>
    rw [run] at ok
    split at ok
    · contradiction
    next u first =>
      obtain ⟨_,_,hc,hf,rfl⟩ := step_ok first
      rw [ih ok]
      simp [Book.post,total_append,total,internal_row (posted hc hf),internalSum,Nat.add_assoc]



def amountAt (b : Book) (g : Line → Money) (i : EventId) : Nat :=
  ((b.lookup i).map g).getD 0

def sumIds (ids : List EventId) (q : EventId → Nat) : Nat :=
  ids.foldr (fun i s => q i + s) 0

theorem lookup_once (one : Once b) (mem : l ∈ b.entries) :
    b.lookup l.event.id = some l := by
  have h := one l.event.id
  simp only [Book.ids,Book.events] at h
  unfold Book.lookup
  generalize b.entries = ls at h mem ⊢
  induction ls with
  | nil => contradiction
  | cons u us ih =>
    simp only [List.map_cons,occurrences] at h
    rcases List.mem_cons.mp mem with rfl|m
    · simp [List.find?_cons]
    have test : u.event.id ≠ l.event.id := by
      intro same
      have present := (occurrences_pos l.event.id _).mpr
        (List.mem_map_of_mem Event.id (List.mem_map_of_mem Line.event m))
      rw [if_pos same] at h
      omega
    have ne : (u.event.id == l.event.id) = false := by simpa using test
    simp [List.find?_cons,ne,ih (by omega) m]

theorem sum_ids (one : Once b) (g : Line → Money) :
    sumIds b.ids (amountAt b g) = total g b.entries := by
  have go (ls : List Line) (mem : ∀ l ∈ ls, l ∈ b.entries) :
      sumIds ((ls.map Line.event).map Event.id) (amountAt b g) = total g ls := by
    induction ls with
    | nil => rfl
    | cons head tail ih =>
      change amountAt b g head.event.id + sumIds _ (amountAt b g) = g head + total g tail
      rw [ih (fun l m => mem _ (.tail _ m))]
      simp [amountAt,lookup_once one (mem _ (.head ..))]
  exact go _ (fun _ m => m)

theorem cost_once (one : Once b) (mem : l ∈ b.entries) (k : Pool) :
    b.cost l.event.id k = l.cost l.event.id k := by
  obtain ⟨left,right,pos⟩ := locate_line mem
  have bound := one l.event.id
  simp only [Book.ids,Book.events,pos,List.map_append,List.map_cons,
    occurrences_append,occurrences,ite_true] at bound
  have hl := absent_cost l.event.id k left (by omega)
  have hr := absent_cost l.event.id k right (by omega)
  simp only [Book.cost,pos,total_append,total,hl,hr,Nat.zero_add,Nat.add_zero]

structure AtID (b : Book) (l : Line) : Prop where
  mem : l ∈ b.entries
  occurs : occurrences l.event.id b.ids = 1
  lookup : b.lookup l.event.id = some l
  values : ∀ g, amountAt b g l.event.id = g l
  paid : b.cost l.event.id .credited = l.credited
  extra : b.cost l.event.id .excess = l.excess
  covered : b.reimbursed l.event.id .credited + b.reimbursed l.event.id .excess ≤ l.received

theorem by_id {principal : Nat} (sound : Sound principal b) (mem : l ∈ b.entries) :
    AtID b l := by
  have m : l.event.id ∈ b.ids := List.mem_map_of_mem _ (List.mem_map_of_mem _ mem)
  have up := sound.once l.event.id
  have low := (occurrences_pos _ _).mpr m
  have hl := lookup_once sound.once mem
  have pc := cost_once sound.once mem .credited
  have pe := cost_once sound.once mem .excess
  simp only [Line.cost,ite_true] at pc pe
  refine ⟨mem,by omega,hl,fun g => by simp [amountAt,hl],pc,pe,?_⟩
  have c := sound.within l.event.id .credited
  have r := sound.within l.event.id .excess
  rw [pc] at c
  rw [pe] at r
  exact Nat.le_trans (Nat.add_le_add c r) (Nat.le_of_eq (line_bounds _).2.1)

structure Balance (t : Terms) (xs : List Event) (b : Book) : Prop where
  terms : b.terms = t
  trace : b.events = xs
  sound : Sound t.principal b
  external : Compare.B.readZ b = Compare.B.totals t xs
  cash : b.cash = (Compare.B.sums t xs).1
  offset : b.offset = (Compare.B.sums t xs).2
  internal : total returned b.entries = internalSum t xs
  roles : b.remaining + (b.creditedBy .original + b.creditedBy .incoming +
    b.creditedBy .surety + b.offset) = t.principal
  credited : b.credited = min t.principal (b.cash + b.offset)
  remaining : b.remaining = t.principal - (b.cash + b.offset)
  excess : b.excess = b.cash + b.offset - t.principal
  over : b.excess ≤ b.cash
  cap : b.creditedBy .surety + b.offset ≤ b.credited ∧ b.credited ≤ t.principal
  settled : b.remaining = 0 ↔ t.principal ≤ b.cash + b.offset
  surplus : 0 < b.excess ↔ t.principal < b.cash + b.offset
  rows : ∀ l ∈ b.entries, AtID b l
  sums : ∀ g, sumIds (xs.map Event.id) (amountAt b g) = total g b.entries

theorem balance (dist : Timeline.Distinct t)
    (ok : run t (qualify p) (.initial t) xs = .ok b) : Balance t xs b := by
  obtain ⟨sound,trace⟩ := run_sound (initial_sound _) ok
  have ev : b.events = xs := trace
  have qty := Compare.B.turnover ok
  have ret := internal_turnover ok
  simp only [Book.initial,Book.cash,Book.offset,total,Nat.zero_add] at qty ret
  have idSum (g : Line → Money) := sum_ids sound.once g
  simp only [Book.ids,ev] at idSum
  have split := by_role b
  obtain ⟨h1,h2,h3,h4⟩ := sound.balance
  refine ⟨run_terms ok,ev,sound,Compare.B.z_total dist ok,qty.1,qty.2,ret,
    ?_,?_,?_,?_,?_,?_,?_,?_,fun _ m => by_id sound m,idSum⟩
  all_goals simp only [Money] at *; omega



structure Next (t : Terms) (p : Rules) (b : Book) (e : Event) (v : Book) : Prop where
  actual : step t (qualify p) b e = .ok v
  fresh : e.id ∉ b.ids
  trace : v.events = b.events ++ [e]
  accepted : ∃ f, classify t (qualify p) b e = .ok f ∧ Posted t p b e f ∧ v = b.post e f
  preserve : Sound t.principal b → Sound t.principal v
  oldView : Compare.B.readZ v = Compare.B.advance t (Compare.B.readZ b) e
  delta : ∃ l, v.entries = b.entries ++ [l] ∧ l.event = e ∧ l.prior = b.remaining ∧
    v.remaining + l.credited = b.remaining ∧
    (∀ g, total g v.entries = total g b.entries + g l) ∧
    l.credited + l.excess = l.cash + l.offset ∧ returned l = internalAmount t e

theorem one_step (dist : Timeline.Distinct t)
    (ok : step t (qualify p) b e = .ok v) : Next t p b e v := by
  obtain ⟨fresh,f,hc,hf,rfl⟩ := step_ok ok
  have row := posted hc hf
  let l : Line := ⟨e,b.remaining,f⟩
  refine ⟨ok,fresh,events_post _ _ _,⟨f,hc,row,rfl⟩,?_,Compare.B.z_step dist ok,
    l,rfl,rfl,rfl,?_,?_,(line_bounds l).2.1,internal_row row⟩
  · exact fun s => ⟨post_balance s.balance _ _,post_once s.once _ _ fresh,post_within s.within _ _ hf⟩
  · exact (Nat.add_comm l.remaining l.credited).trans (line_bounds l).1
  · intro g; simp [Book.post,l,total_append,total]

theorem extend (dist : Timeline.Distinct t)
    (past : run t (qualify p) (.initial t) xs = .ok b)
    (ok : step t (qualify p) b e = .ok v) :
    Next t p b e v ∧ run t (qualify p) (.initial t) (xs ++ [e]) = .ok v ∧
    Balance t (xs ++ [e]) v := by
  have h : run t (qualify p) (.initial t) (xs ++ [e]) = .ok v := by
    rw [run_append,past];simp [run,ok]
  exact ⟨one_step dist ok,h,balance dist h⟩

end Mixed.B

import Dogma.OffsetHistoryProof






set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace Dogma.Offset.Register.Audit.Catalog.Linked

structure Journal where
  src : Source
  tape : List Event
  date : Moment
  policy : Policy := {}
  social : Veto.Social := .either

abbrev World := Bool × Bool
abbrev Choice := Option (Bond × Bool)

def slice (j : Journal) := through j.tape j.date



def gap (s : Source) (e : Event) : Option Hearing.File := do
  let .delivery k _ := e.what | none
  let c ← s.copies k
  let f ← s.acts c.act
  if ((query s.entries (id f.d.passive.b)).bind Entry.setting).isNone then some f else none

def holes (j : Journal) := (slice j).filterMap (gap j.src)

theorem gap_iff (s e f) : gap s e = some f ↔
    (∃ k who c, e.what = .delivery k who ∧ s.copies k = some c ∧ s.acts c.act = some f) ∧
    (query s.entries (id f.d.passive.b)).bind Entry.setting = none := by
  cases m : e.what with
  | payment => simp [gap,m]
  | delivery k who =>
    cases cp : s.copies k with
    | none => simp [gap,m,cp]
    | some c =>
      cases fd : s.acts c.act with
      | none => simp [gap,m,cp,fd]
      | some g =>
        simp [gap,m,cp,fd,Option.isNone_iff_eq_none]
        by_cases h : g = f
        · subst g; simp
        simp [h]

theorem holes_iff (j f) : f ∈ holes j ↔
    ∃ e ∈ slice j, (∃ k who c, e.what = .delivery k who ∧
      j.src.copies k = some c ∧ j.src.acts c.act = some f) ∧
      (query j.src.entries (id f.d.passive.b)).bind Entry.setting = none := by
  suffices ∀ xs : List Event, f ∈ xs.filterMap (gap j.src) ↔
      ∃ e ∈ xs, gap j.src e = some f by
    simp only [holes,this,gap_iff]
  intro xs
  induction xs with
  | nil => simp [List.filterMap]
  | cons e xs ih =>
    cases k : gap j.src e <;>
      simp [List.filterMap,k,ih,List.mem_cons,or_and_right,exists_or,eq_comm]

inductive Domain where
  | fixed
  | shared (b : Bond)
  | outside
  deriving DecidableEq, Repr

def quiet (b : Bond) (f : Hearing.File) :=
  decide (f.d.passive.b = b ∧ f.canPrepay = false ∧ f.d.passive.permittedEarly = false)



def domain (j : Journal) : Domain :=
  match holes j with
  | [] => .fixed
  | f :: fs =>
    let b := f.d.passive.b
    if (query j.src.entries (id b)).any (fun r => decide (r.right.b = b ∧ r.setting = none)) &&
       (f :: fs).all (quiet b) then .shared b else .outside

theorem shared_iff (j b) : domain j = .shared b ↔
    holes j ≠ [] ∧ (∃ r, query j.src.entries (id b) = some r ∧ r.right.b = b ∧ r.setting = none) ∧
    ∀ f ∈ holes j, f.d.passive.b = b ∧ f.canPrepay = false ∧ f.d.passive.permittedEarly = false := by
  have test (u : Bond) :
      (query j.src.entries (id u)).any (fun r => decide (r.right.b = u ∧ r.setting = none)) = true ↔
        ∃ r, query j.src.entries (id u) = some r ∧ r.right.b = u ∧ r.setting = none := by
    cases query j.src.entries (id u) <;> simp [Option.any]
  unfold domain
  cases holes j with
  | nil => simp
  | cons f fs =>
    dsimp only
    constructor
    · split
      · rename_i ok
        rintro eq
        cases eq
        simp only [Bool.and_eq_true,test,List.all_eq_true,quiet,decide_eq_true_eq] at ok
        exact ⟨by simp,ok⟩
      intro eq; contradiction
    rintro ⟨_,r,all⟩
    cases (all f (List.mem_cons_self ..)).1
    apply if_pos
    simp only [Bool.and_eq_true,test,List.all_eq_true,quiet,decide_eq_true_eq]
    exact ⟨r,all⟩

def choices (j : Journal) : List Choice :=
  match domain j with
  | .fixed => [none]
  | .shared b => [some (b,false),some (b,true)]
  | .outside => []

def clause (b : Bond) (x : Bool) : Early.Setting :=
  ⟨b,true,true,[⟨b.key,.terms,x⟩],false⟩

theorem clause_right (b x v) :
    Early.right v .illustration (clause b x) = (if x then .yes else .no) := by
  cases x <;> cases v <;> simp [Early.right,Early.business,Early.decideTime,Early.admitEarly,
    Early.ground,clause]

def put (b : Bond) (x : Bool) (r : Entry) :=
  if r.right.b = b ∧ r.setting = none then {r with setting := some (clause b x)} else r

def mark (b : Bond) (x : Bool) (f : Hearing.File) :=
  if quiet b f then toggle f x else f



def fill (s : Source) (b : Bond) (x : Bool) : Source :=
  {s with entries := s.entries.map (put b x), acts := fun i => (s.acts i).map (mark b x)}

def source (j : Journal) : Choice → Source
  | none => j.src
  | some (b,x) => fill j.src b x

theorem put_title (b x r) : (put b x r).right = r.right ∧ (put b x r).born = r.born ∧
    (put b x r).statute = r.statute ∧ (put b x r).kind = r.kind := by
  unfold put; split <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem lookup (s b x i) :
    query (fill s b x).entries i = (query s.entries i).map (put b x) := by
  suffices ∀ rs, find (rs.map (put b x)) (number i) =
      (find rs (number i)).map (put b x) from this s.entries
  intro rs
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,find,(put_title b x r).1,ih]
    split <;> rfl

theorem synchronized (j b) (openCase : domain j = .shared b) (x : Bool) :
    (query (fill j.src b x).entries (id b)).bind Entry.setting = some (clause b x) ∧
    (∀ i f, j.src.acts i = some f → f ∈ holes j →
      (fill j.src b x).acts i = some (toggle f x)) ∧
    (∀ i, i ≠ id b → query (fill j.src b x).entries i = query j.src.entries i) := by
  obtain ⟨_,⟨r,hit,eq,miss⟩,all⟩ := (shared_iff ..).mp openCase
  refine ⟨by simp [lookup,hit,put,eq,miss],?_,?_⟩
  · intro i f act mem
    have h : quiet b f = true := decide_eq_true (all f mem)
    simp [fill,act,mark,h]
  intro i ne
  rw [lookup]
  cases hit' : query j.src.entries i with
  | none => rfl
  | some u =>
    have other : u.right.b ≠ b := by
      intro h
      have num := (found _ _ _ hit').2
      exact ne (((distinct (id u.right.b) i).mp num).symm.trans (congrArg id h))
    simp [put,other]

theorem unchanged (j a) :
    (source j a).copies = j.src.copies ∧ (source j a).sheets = j.src.sheets ∧
    (source j a).bar = j.src.bar ∧ (source j a).trade = j.src.trade ∧
    History.worlds (source j a) = History.worlds j.src := by
  cases a with
  | none => exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  | some u => cases u; exact ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem verify_fill (s b x k) : verify (fill s b x) k = verify s k := by
  cases cp : s.copies k with
  | none => simp [verify,fill,cp]
  | some c =>
    cases act : s.acts c.act with
    | none => simp [verify,fill,cp,act]
    | some f =>
      simp only [verify,fill,cp,act,Option.map]
      unfold mark
      split <;> rfl

theorem sameChecks (j a) :
    clean (source j a).entries = clean j.src.entries ∧ problems (source j a) = problems j.src := by
  cases a with
  | none => exact ⟨rfl,rfl⟩
  | some u =>
    obtain ⟨b,x⟩ := u
    constructor
    · simp only [source,fill,clean,List.map_map,Function.comp_def,(put_title b x _).1]
    funext e
    simp only [problems,source,verify_fill]

def run (j : Journal) (a : Choice) :=
  History.review (source j a) j.policy j.social j.tape j.date

def review (j : Journal) := (choices j).map fun a => (a,run j a)

theorem returned_iff (j a r) : (a,r) ∈ review j ↔ a ∈ choices j ∧ run j a = r := by
  simp only [review,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨_,m,rfl,h⟩ => ⟨m,h⟩,fun ⟨m,h⟩ => ⟨a,m,rfl,h⟩⟩



theorem invalid (j a) (bad : ¬ Maturity.Checked j.src j.tape j.date) :
    run j a = History.review j.src j.policy j.social j.tape j.date := by
  obtain ⟨c,p⟩ := sameChecks j a
  unfold Maturity.Checked at bad
  simp only [run,History.review,Maturity.screen,c,p]
  by_cases u : clean j.src.entries = true
  · by_cases v : Trace.ordered (through j.tape j.date) = true
    · have w : (through j.tape j.date).filterMap (problems j.src) ≠ [] := fun e => bad ⟨u,v,e⟩
      simp [u,v,w,Except.map]
    simp [u,v,Except.map]
  simp [u,Except.map]

theorem bridge (j) (full : holes j = []) :
    review j = [(none,History.review j.src j.policy j.social j.tape j.date)] := by
  simp only [review,choices,domain,full]; rfl

theorem noGaps (j) (known : ∀ e ∈ slice j, ∀ k who c f, e.what = .delivery k who →
    j.src.copies k = some c → j.src.acts c.act = some f →
    (query j.src.entries (id f.d.passive.b)).bind Entry.setting ≠ none) : holes j = [] := by
  cases h : holes j with
  | nil => rfl
  | cons f fs =>
    have mem : f ∈ holes j := h.symm ▸ List.mem_cons_self ..
    obtain ⟨e,m,⟨k,who,c,msg,cp,fd⟩,miss⟩ := (holes_iff ..).mp mem
    exact False.elim (known e m k who c f msg cp fd miss)

theorem sameCut (j : Journal) (ys) (h : through ys j.date = slice j) :
    review {j with tape := ys} = review j := by
  have eq : holes {j with tape := ys} = holes j := congrArg (List.filterMap (gap j.src)) h
  have cs : choices {j with tape := ys} = choices j := by simp only [choices,domain,eq]
  rw [review,cs,review]
  have k (a) : run {j with tape := ys} a = run j a :=
    History.sameCut _ _ _ _ _ _ h
  simp only [k]

end Dogma.Offset.Register.Audit.Catalog.Linked

import Dogma.LatePapers
set_option autoImplicit false
namespace Dogma.Redress.Delay.Register.Schedule

inductive Test where
  | now
  | onRequest
  deriving DecidableEq, Repr



abbrev Enclosures := List (Key × Key)
def mention (e : Request) (k : Key) : Request :=
  {e with what:={e.what with invokes:=some k}}

def fresh (seen : List Key) : List Key → List Key
  | [] => []
  | k::ks =>
    if k ∈ seen then fresh seen ks else k::fresh (k::seen) ks

theorem fresh_iff (a : Key) (s ks : List Key) :
    a ∈ fresh s ks ↔ a ∈ ks ∧ a ∉ s := by
  induction ks generalizing s with
  | nil => simp [fresh]
  | cons k ks ih =>
    by_cases member : k ∈ s <;> by_cases h : a=k
    · subst a; simp [fresh,member,ih]
    · simp [fresh,member,h,ih]
    · simp [fresh,member,h]
    · simp [fresh,member,h,ih]

def papersFor (xs : Enclosures) (e : Request) :=
  let ks := (xs.filter fun p => p.1==e.uid).map Prod.snd
  e :: (fresh e.what.invokes.toList ks).map (mention e)

theorem listed (xs e y) :
    y ∈ papersFor xs e ↔ y=e ∨ ∃ k, (e.uid,k) ∈ xs ∧ mention e k=y := by
  simp only [papersFor,List.mem_cons,List.mem_map,List.mem_filter,beq_iff_eq,fresh_iff]
  constructor
  · rintro (h|⟨k,⟨⟨⟨i,j⟩,⟨q,v⟩,a⟩,_⟩,g⟩)
    · exact .inl h
    change i=e.uid at v
    change j=k at a
    cases a; cases v
    exact .inr ⟨_,q,g⟩
  rintro (h|⟨k,q,rfl⟩)
  · exact .inl h
  by_cases b : k ∈ e.what.invokes.toList
  · left
    cases h : e.what.invokes <;> simp [h] at b
    have eq : some k=e.what.invokes := by rw [b,h]
    unfold mention
    rw [eq]
  exact .inr ⟨k,⟨⟨(e.uid,k),⟨q,rfl⟩,rfl⟩,b⟩,rfl⟩

theorem oneLetter (xs e y) (h : y ∈ papersFor xs e) :
    y.uid=e.uid ∧ y.deal=e.deal ∧ y.time=e.time ∧ context y=context e ∧
    y.what.obligation=e.what.obligation ∧ y.what.creditor=e.what.creditor ∧
    y.what.debtor=e.what.debtor := by
  rcases (listed ..).mp h with rfl|⟨_,_,rfl⟩ <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩



abbrev History := Moment → Calendar
def earlier (m : File) (c : History) (before : List Request) : History :=
  fun t => after {m with cut:=t} (c t) before

def assess (v : Test) (c : History) (m : File) (e : Request) :=
  let today := due (c m.cut) m e
  match v with
  | .now => today
  | .onRequest =>
    if due (c e.time) {m with cut:=e.time} e=today then today else none

def At (v : Test) (c : History) (m : File) (e : Request) (b : Bond) :=
  Supports (c m.cut) m e b ∧ (v=.onRequest → Supports (c e.time) {m with cut:=e.time} e b)

theorem review (v c m e b) : assess v c m e=some b ↔ At v c m e b := by
  cases v with
  | now => simp [assess,At,due_iff]
  | onRequest =>
    simp only [assess,At,← due_iff,true_implies]
    split
    · next eq => rw [eq]; simp
    · next ne =>
      exact ⟨by intro h; contradiction,fun ⟨x,y⟩ => (ne (y.trans x.symm)).elim⟩

def scan (v : Test) (m : File) (xs : Enclosures) (c : History) :
    List Request → List (Option Bond)
  | [] => []
  | e::rest => (papersFor xs e).map (assess v c m) ++ scan v m xs (earlier m c [e]) rest

def HasFrom (v m xs c) (es : List Request) (b : Bond) :=
  ∃ before e rest, es=before++e::rest ∧
    ∃ y ∈ papersFor xs e, At v (earlier m c before) m y b

private theorem inParts {α : Type} (a : α) (xs ys : List α) :
    a ∈ xs++ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,or_assoc]

theorem scan_iff (v m xs c es b) : some b ∈ scan v m xs c es ↔ HasFrom v m xs c es b := by
  induction es generalizing c with
  | nil =>
    constructor
    · simp [scan]
    rintro ⟨l,_,_,eq,_⟩
    cases l <;> contradiction
  | cons e es ih =>
    rw [scan,inParts,List.mem_map,ih]
    simp only [review]
    constructor
    · rintro (h|⟨l,y,ys,rfl,u⟩)
      · exact ⟨[],e,es,rfl,h⟩
      exact ⟨e::l,y,ys,rfl,u⟩
    rintro ⟨l,y,ys,eq,u⟩
    cases l with
    | nil => cases eq; exact .inl u
    | cons f l =>
      obtain ⟨rfl,k⟩ := List.cons.inj eq
      exact .inr ⟨l,y,ys,k,u⟩

def allItems (v m xs) (c : Calendar) (es) := scan v m xs (fun _ => c) es
def Has (v m xs) (c : Calendar) (es b) := HasFrom v m xs (fun _ => c) es b

theorem allItems_iff (v m xs c es b) : some b ∈ allItems v m xs c es ↔ Has v m xs c es b :=
  scan_iff _ _ _ _ _ _

def collect (os : List (Option Bond)) := os.foldr includeOnce []

theorem member (b os) : b ∈ collect os ↔ some b ∈ os := by
  induction os with
  | nil => simp [collect]
  | cons o os ih =>
    change b ∈ includeOnce o (collect os) ↔ _
    rw [include_iff,ih,List.mem_cons,eq_comm (a:=o)]

theorem same (v m xs c es b d) (x : Has v m xs c es b) (y : Has v m xs c es d)
    (k : b.key=d.key) : b=d := by
  obtain ⟨l,e,_,_,u,_,h,_⟩ := x
  obtain ⟨l',e',_,_,u',_,h',_⟩ := y
  have r := (due_iff ..).mpr h
  have s := (due_iff ..).mpr h'
  have ref := (reference _ _ _ _ r).1
  rw [k] at ref
  exact (fixed _ _ _ _ _ _ _ r s (ref.trans (reference _ _ _ _ s).1.symm)).1

theorem once (os) (h : ∀ b d : Bond, some b ∈ os → some d ∈ os → b.key=d.key → b=d) :
    EventKeys.Unique ((collect os).map Bond.key) := by
  induction os with
  | nil => exact .nil
  | cons o os ih =>
    have tail := ih fun b d p q => h b d (List.mem_cons_of_mem o p) (List.mem_cons_of_mem o q)
    change EventKeys.Unique ((includeOnce o (collect os)).map Bond.key)
    cases o with
    | none => exact tail
    | some b =>
      by_cases b0 : b ∈ collect os
      · simpa only [includeOnce,if_pos b0] using tail
      simp only [includeOnce,if_neg b0,List.map_cons]
      refine .add ?_ tail
      intro hx
      obtain ⟨d,w,eq⟩ := List.mem_map.mp hx
      cases h d b (List.mem_cons_of_mem _ ((member ..).mp w)) (List.mem_cons_self _ _) eq
      exact b0 w

end Dogma.Redress.Delay.Register.Schedule

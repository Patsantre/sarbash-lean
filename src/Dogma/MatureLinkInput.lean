import Dogma.OffsetLinkedAnswer




set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace Dogma.Offset.Register.Audit.Catalog.MatureLink
open Linked



def skip (p : Policy) (e : Event) (f : Hearing.File) :=
  p.law.view.early == .whenReceived && due (initial p.law f e.time) f.d.passive.term

def candidate (j : Journal) (e : Event) : Option Bond := do
  let f ← gap j.src e
  if skip j.policy e f then none else some f.d.passive.b

def Need (j : Journal) (b : Bond) :=
  ∃ e ∈ slice j, ∃ k who c f, e.what = .delivery k who ∧
    j.src.copies k = some c ∧ j.src.acts c.act = some f ∧ f.d.passive.b = b ∧
    (query j.src.entries (id b)).bind Entry.setting = none ∧
    ¬ (j.policy.law.view.early = .whenReceived ∧
       Mature (initial j.policy.law (stamped f c e) e.time) f.d.passive.term)

def keys : List Bond → List Bond
  | [] => []
  | b :: bs => if b ∈ bs then keys bs else b :: keys bs

theorem key_mem (b bs) : b ∈ keys bs ↔ b ∈ bs := by
  induction bs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c ∈ cs
    · rw [keys,if_pos h,ih,List.mem_cons]
      exact ⟨Or.inr,fun p => p.elim (fun e => e.symm ▸ h) (fun k => k)⟩
    simp [keys,h,ih]

def questions (j : Journal) := keys ((slice j).filterMap (candidate j))

theorem skip_iff (p e f c) : skip p e f = true ↔
    p.law.view.early = .whenReceived ∧
      Mature (initial p.law (stamped f c e) e.time) f.d.passive.term := by
  simp only [skip,Bool.and_eq_true,beq_iff_eq,due_iff]
  rfl

theorem question_iff (j b) : b ∈ questions j ↔ Need j b := by
  have mem (es : List Event) : b ∈ es.filterMap (candidate j) ↔
      ∃ e ∈ es, candidate j e = some b := by
    induction es with
    | nil => simp [List.filterMap]
    | cons a es ih =>
      cases h : candidate j a <;>
        simp [List.filterMap,h,ih,List.mem_cons,or_and_right,exists_or,eq_comm]
  rw [questions,key_mem,mem]
  constructor
  · rintro ⟨e,m,t⟩
    cases hit : gap j.src e with
    | none => simp [candidate,hit] at t
    | some f =>
      obtain ⟨⟨k,who,c,msg,cp,act⟩,u⟩ := (gap_iff ..).mp hit
      by_cases s : skip j.policy e f = true
      · simp [candidate,hit,s] at t
      simp [candidate,hit,s] at t
      subst b
      exact ⟨e,m,k,who,c,f,msg,cp,act,rfl,u,fun h => s ((skip_iff ..).mpr h)⟩
  rintro ⟨e,m,k,who,c,f,msg,cp,act,rfl,u,h⟩
  have hit := (gap_iff j.src e f).mpr ⟨⟨k,who,c,msg,cp,act⟩,u⟩
  have s : skip j.policy e f ≠ true := fun t => h ((skip_iff _ _ _ c).mp t)
  exact ⟨e,m,by simp [candidate,hit,s]⟩

theorem earlier (j e k who c f) (m : e ∈ slice j) (msg : e.what = .delivery k who)
    (cp : j.src.copies k = some c) (act : j.src.acts c.act = some f)
    (u : (query j.src.entries (id f.d.passive.b)).bind Entry.setting = none)
    (late : ¬ Mature (initial j.policy.law (stamped f c e) e.time) f.d.passive.term) :
    f.d.passive.b ∈ questions j :=
  (question_iff ..).mpr ⟨e,m,k,who,c,f,msg,cp,act,rfl,u,fun h => late h.2⟩



def eligible (j : Journal) := (holes j).all fun f =>
  let b := f.d.passive.b
  (query j.src.entries (id b)).any (fun r => decide (r.right.b = b ∧ r.setting = none)) &&
    quiet b f

def Supported (j : Journal) := ∀ f ∈ holes j,
  (∃ r, query j.src.entries (id f.d.passive.b) = some r ∧ r.right.b = f.d.passive.b ∧
    r.setting = none) ∧ f.canPrepay = false ∧ f.d.passive.permittedEarly = false

theorem eligible_iff (j) : eligible j = true ↔ Supported j := by
  unfold eligible Supported
  rw [List.all_eq_true]
  apply forall_congr'; intro f
  apply forall_congr'; intro _
  dsimp only
  cases h : query j.src.entries (id f.d.passive.b) <;> simp [Option.any,quiet,h]

abbrev Answers := List (Bond × Bool)
abbrev Values := Bond → Bool

def assignments : List Bond → List Answers
  | [] => [[]]
  | b :: bs =>
    let t := assignments bs
    t.map ((b,false) :: ·) ++ t.map ((b,true) :: ·)

def codeOf (bs : List Bond) (v : Values) : Answers := bs.map fun b => (b,v b)

def Unique : List Bond → Prop
  | [] => True
  | b :: bs => b ∉ bs ∧ Unique bs

theorem unique_keys (bs) : Unique (keys bs) := by
  induction bs with
  | nil => exact True.intro
  | cons b bs ih =>
    rw [keys]; split
    · exact ih
    exact ⟨fun m => by have := (key_mem ..).mp m; contradiction,ih⟩

theorem map_eq {α β : Type} (xs : List α) (f g : α → β)
    (h : ∀ i ∈ xs, f i = g i) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons,a,ih b]

theorem append_iff {α : Type} (a : α) (xs ys : List α) :
    a ∈ xs ++ ys ↔ a ∈ xs ∨ a ∈ ys := by
  induction xs <;> simp_all [or_assoc]

theorem assignments_iff (bs a) (u : Unique bs) :
    a ∈ assignments bs ↔ ∃ v, a = codeOf bs v := by
  induction bs generalizing a with
  | nil =>
    simp only [assignments,List.mem_cons,List.not_mem_nil,or_false,codeOf,List.map_nil]
    exact ⟨fun e => ⟨fun _ => false,e⟩,fun ⟨_,e⟩ => e⟩
  | cons b bs ih =>
    have start (x : Bool) (t) (h : t ∈ assignments bs) :
        ∃ v, (b,x) :: t = codeOf (b :: bs) v := by
      obtain ⟨v,rfl⟩ := (ih t u.2).mp h
      let w : Values := fun c => if c = b then x else v c
      refine ⟨w,?_⟩
      simp only [codeOf,List.map_cons,show w b = x by simp [w]]
      apply congrArg (List.cons _)
      apply map_eq
      intro c m
      have ne : c ≠ b := by rintro rfl; exact u.1 m
      simp [w,ne]
    simp only [assignments,append_iff,List.mem_map]
    constructor
    · rintro (⟨t,h,rfl⟩|⟨t,h,rfl⟩) <;> exact start _ _ h
    rintro ⟨v,rfl⟩
    have h := (ih _ u.2).mpr ⟨v,rfl⟩
    cases eq : v b
    · exact Or.inl ⟨_,h,by simp [codeOf,eq]⟩
    exact Or.inr ⟨_,h,by simp [codeOf,eq]⟩

def versions (j : Journal) := if eligible j then assignments (questions j) else []

theorem versions_iff (j a) : a ∈ versions j ↔ Supported j ∧ ∃ v, a = codeOf (questions j) v := by
  unfold versions
  rw [← eligible_iff]
  by_cases e : eligible j = true
  · rw [if_pos e,assignments_iff (questions j) a (unique_keys _),and_iff_right e]
  simp [e]

def pick : Answers → Bond → Option Bool
  | [], _ => none
  | (b,x) :: a, c => if c = b then some x else pick a c

theorem pick_code (bs v b) :
    pick (codeOf bs v) b = if b ∈ bs then some (v b) else none := by
  induction bs with
  | nil => simp [codeOf,pick]
  | cons h t ih =>
    change pick ((h,v h)::codeOf t v) b = _
    by_cases e : b = h
    · simp [pick,e]
    simp [pick,e,ih]

def supply (a : Answers) (r : Entry) :=
  match pick a r.right.b with
  | none => r
  | some x => put r.right.b x r

def sign (a : Answers) (f : Hearing.File) :=
  match pick a f.d.passive.b with
  | none => f
  | some x => mark f.d.passive.b x f

def replay (j : Journal) (a : Answers) : Journal :=
  {j with src := {j.src with
    entries := j.src.entries.map (supply a)
    acts := fun i => (j.src.acts i).map (sign a)}}

theorem replay_nil (j) : replay j [] = j := by
  have e : supply [] = fun r => r := rfl
  have k : (fun i => (j.src.acts i).map (sign [])) = j.src.acts := by
    funext i; cases j.src.acts i <;> rfl
  simp [replay,e,k]

theorem replay_one (j b x) : replay j [(b,x)] = {j with src := fill j.src b x} := by
  have e : supply [(b,x)] = put b x := by
    funext r
    by_cases h : r.right.b = b <;> simp [supply,pick,put,h]
  have k : sign [(b,x)] = mark b x := by
    funext f
    by_cases h : f.d.passive.b = b <;> simp [sign,pick,mark,quiet,h]
  simp only [replay,e,k,fill]

theorem title_supply (a r) : (supply a r).right = r.right ∧
    (supply a r).born = r.born ∧ (supply a r).statute = r.statute ∧
    (supply a r).kind = r.kind := by
  unfold supply; split
  · exact ⟨rfl,rfl,rfl,rfl⟩
  exact put_title ..

theorem find_map (a xs i) : find (xs.map (supply a)) i = (find xs i).map (supply a) := by
  induction xs with
  | nil => rfl
  | cons r xs ih =>
    simp only [List.map_cons,find,(title_supply a r).1,ih]
    split <;> rfl

theorem unchanged (j a) :
    (replay j a).src.copies = j.src.copies ∧ (replay j a).src.sheets = j.src.sheets ∧
    (replay j a).src.bar = j.src.bar ∧ History.worlds (replay j a).src = History.worlds j.src ∧
    (replay j a).tape = j.tape ∧ (replay j a).date = j.date ∧
    (Maturity.Checked (replay j a).src j.tape j.date ↔ Maturity.Checked j.src j.tape j.date) := by
  have cl : clean (replay j a).src.entries = clean j.src.entries := by
    simp only [clean,replay,List.map_map,Function.comp_def,(title_supply a _).1]
  have vr (k) : verify (replay j a).src k = verify j.src k := by
    cases cp : j.src.copies k with
    | none => simp [verify,replay,cp]
    | some c =>
      cases act : j.src.acts c.act with
      | none => simp [verify,replay,cp,act]
      | some f =>
        simp only [verify,replay,cp,act,Option.map]
        cases u : pick a f.d.passive.b <;> cases h : quiet f.d.passive.b f <;>
          simp only [sign,u,mark,h,if_true,Bool.false_eq_true,if_false] <;> rfl
  have pr : problems (replay j a).src = problems j.src := by
    funext e; simp only [problems,vr]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by simp only [Maturity.Checked,cl,pr]⟩


theorem answer_iff (j a) (mem : a ∈ versions j) (b) :
    (∃ x, pick a b = some x) ↔ Need j b := by
  obtain ⟨_,v,rfl⟩ := (versions_iff ..).mp mem
  rw [pick_code,← question_iff]
  split <;> simp_all

theorem oneAnswer (j a) (mem : a ∈ versions j) (b) (need : Need j b) :
    ∃ x, pick a b = some x ∧
      (query (replay j a).src.entries (id b)).bind Entry.setting = some (clause b x) ∧
      ∀ i f, j.src.acts i = some f → f ∈ holes j → f.d.passive.b = b →
        (replay j a).src.acts i = some (toggle f x) := by
  obtain ⟨x,h⟩ := (answer_iff j a mem b).mpr need
  have ok := ((versions_iff ..).mp mem).1
  obtain ⟨e,m,k,w,c,f,msg,cp,act,rfl,u,_⟩ := need
  obtain ⟨⟨r,q,t,l⟩,_⟩ := ok f ((holes_iff ..).mpr ⟨e,m,⟨k,w,c,msg,cp,act⟩,u⟩)
  refine ⟨x,h,?_,?_⟩
  · unfold query at *
    simp [replay,find_map,q,supply,t,h,put,l]
  intro i g fd hg eq
  have y := (ok g hg).2
  have z : quiet g.d.passive.b g = true := decide_eq_true ⟨rfl,y⟩
  have hv : pick a g.d.passive.b = some x := eq.symm ▸ h
  simp [replay,fd,sign,hv,mark,z]

theorem silent (j a b) (mem : a ∈ versions j) (n : ¬ Need j b) :
    (∀ r, r.right.b = b → supply a r = r) ∧
    ∀ f, f.d.passive.b = b → sign a f = f := by
  have h : pick a b = none := by
    cases k : pick a b with
    | none => rfl
    | some x => exact False.elim (n ((answer_iff _ _ mem _).mp ⟨x,k⟩))
  constructor
  · intro r e; simp [supply,e,h]
  intro f e; simp [sign,e,h]

theorem enough (j a) (mem : a ∈ versions j) (ok : Maturity.Checked j.src j.tape j.date)
    (e) (em : e ∈ slice j) :
    Catalog.sufficient (replay j a).src j.policy e = true := by
  cases msg : e.what with
  | payment => simp [Catalog.sufficient,msg]
  | delivery k who =>
    obtain ⟨c,f,_,cp,fd,_⟩ := (authentic ..).mp (Maturity.paper _ _ _ ok _ em _ _ msg)
    have act : (replay j a).src.acts c.act = some (sign a f) := by simp [replay,fd]
    have eq : (sign a f).d.passive.b = f.d.passive.b ∧
        (sign a f).d.passive.term = f.d.passive.term ∧
        initial j.policy.law (stamped (sign a f) c e) e.time =
          initial j.policy.law (stamped f c e) e.time := by
      unfold sign
      cases pick a f.d.passive.b with
      | none => exact ⟨rfl,rfl,rfl⟩
      | some x =>
        cases h : quiet f.d.passive.b f <;>
          simp only [mark,h,if_true,Bool.false_eq_true,if_false] <;>
          repeat' first | constructor | rfl
    apply (Catalog.sufficient_iff (replay j a).src j.policy _ _ _ _ _ msg cp act).mpr
    rw [eq.1,eq.2.1,eq.2.2]
    by_cases m : Mature (initial j.policy.law (stamped f c e) e.time) f.d.passive.term
    · exact .inr (.inr (.inr m))
    apply Or.inr; apply Or.inr; apply Or.inl
    suffices ∃ t, (query (replay j a).src.entries (id f.d.passive.b)).bind Entry.setting =
        some t by
      obtain ⟨t,h⟩ := this
      exact ⟨setting t,congrArg (Option.map setting) h⟩
    cases u : (query j.src.entries (id f.d.passive.b)).bind Entry.setting with
    | none =>
      have h := (question_iff ..).mp (earlier _ _ _ _ _ _ em msg cp fd u m)
      obtain ⟨_,_,ans,_⟩ := oneAnswer j a mem _ h
      exact ⟨_,ans⟩
    | some t =>
      unfold query at *
      cases q : find j.src.entries (number (id f.d.passive.b)) with
      | none => simp [q] at u
      | some r =>
        simp [q] at u
        cases h : pick a r.right.b <;> exact ⟨t,by simp [replay,find_map,q,supply,h,put,u]⟩

end Dogma.Offset.Register.Audit.Catalog.MatureLink

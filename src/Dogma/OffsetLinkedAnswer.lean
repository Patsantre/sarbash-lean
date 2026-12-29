import Dogma.OffsetLinkedQuestion

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Dogma.Offset.Register.Audit.Catalog.Linked



abbrev Probe (α : Type) := Source → Moment → Roll → List Detail.Record → Option α

variable {α β : Type}



def agree [DecidableEq α] (xs : List β) (f : β → Option α) : Option α :=
  match xs with
  | [] => none
  | h :: t => match f h with
    | none => none
    | some v => if t.all (fun x => decide (f x = some v)) then some v else none

theorem agree_iff [DecidableEq α] (xs : List β) (f : β → Option α) (v) :
    agree xs f = some v ↔ xs ≠ [] ∧ ∀ x ∈ xs, f x = some v := by
  cases xs with
  | nil => simp [agree]
  | cons h t =>
    cases e : f h with
    | none => simp [agree,e,List.forall_mem_cons]
    | some u =>
      by_cases eq : u = v
      · subst u
        simp [agree,e,List.forall_mem_cons,List.all_eq_true]
      simp [agree,e,eq,List.forall_mem_cons]

abbrev RowResult := World × Option (Roll × List Detail.Record)

def observe (j : Journal) (p : Probe α) (a : Choice) (r : RowResult) : Option α := do
  let (z,ds) ← r.2
  if z.failure.isSome then none else p (source j a) j.date z ds

def inChoice [DecidableEq α] (j : Journal) (p : Probe α) (a : Choice) : Option α :=
  match run j a with
  | .error _ => none
  | .ok rows => agree rows (observe j p a)



def strict [DecidableEq α] (j : Journal) (p : Probe α) :=
  agree (choices j) (inChoice j p)

def Finished (j : Journal) (a : Choice) (x : World) (ls : List Line) (y : Ledger) :=
  let s := source j a
  Admits (.grounded (docs s)) (book s j.social x) (Dates.Roles.runPolicy j.policy)
    {} ((slice j).map action) ls y

theorem path_unique (j a x z u) (h : path j a x z) (k : path j a x u) : z = u :=
  ((advance_iff ..).mpr h).symm.trans ((advance_iff ..).mpr k)

theorem witnessed (j a x rows) (ok : run j a = .ok rows) (w : x ∈ History.worlds j.src) :
    ∃ z, (x,some (z,notes j a x)) ∈ rows ∧ path j a x z := by
  have valid := (ready_iff j a).mp ⟨rows,ok⟩
  let z := advance (.grounded (docs (source j a))) (book (source j a) j.social x)
    (Dates.Roles.runPolicy j.policy) {} ((slice j).map action)
  have h : path j a x z := (advance_iff ..).mp rfl
  obtain ⟨rs,yes,m⟩ := (branch_iff j a x z _).mpr ⟨valid,w,h,rfl⟩
  cases Except.ok.inj (yes.symm.trans ok)
  exact ⟨z,m,h⟩

theorem choice_iff [DecidableEq α] (j : Journal) (p : Probe α) (a v) (mem : a ∈ choices j) :
    inChoice j p a = some v ↔
      Valid j a ∧ ∀ x ∈ History.worlds j.src, ∃ ls y, Finished j a x ls y ∧
        p (source j a) j.date ⟨y,ls,none⟩ (notes j a x) = some v := by
  rw [← valid_iff j a mem]
  constructor
  · intro h
    cases ok : run j a with
    | error => simp [inChoice,ok] at h
    | ok rows =>
      rw [inChoice,ok] at h
      refine ⟨(ready_iff ..).mp ⟨rows,ok⟩,?_⟩
      intro x w
      obtain ⟨⟨y,ls,fail⟩,hit,good⟩ := witnessed _ _ _ _ ok w
      have proof := ((agree_iff ..).mp h).2 _ hit
      cases fail with
      | some i => simp [observe] at proof
      | none => exact ⟨ls,y,good,proof⟩
  rintro ⟨valid,all⟩
  obtain ⟨rows,ok⟩ := (ready_iff ..).mpr valid
  rw [inChoice,ok,agree_iff]
  obtain ⟨⟨_,_,_,m⟩,pop⟩ := History.populated _ _ _ _ _ _ ok
  refine ⟨by intro empty; rw [empty] at m; contradiction,?_⟩
  rintro ⟨x,none|⟨z,ds⟩⟩ hit
  · exact False.elim (pop _ hit)
  obtain ⟨_,w,keep,rfl⟩ := (branch_iff ..).mp ⟨_,ok,hit⟩
  obtain ⟨ls,y,step,answer⟩ := all x w
  have eq := path_unique j a x z ⟨y,ls,none⟩ keep step
  subst z
  exact answer




theorem strict_iff [DecidableEq α] (j : Journal) (p : Probe α) (v) :
    strict j p = some v ↔
      choices j ≠ [] ∧ ∀ a ∈ choices j, Valid j a ∧
        ∀ x ∈ History.worlds j.src, ∃ ls y, Finished j a x ls y ∧
          p (source j a) j.date ⟨y,ls,none⟩ (notes j a x) = some v := by
  rw [strict,agree_iff]
  apply and_congr_right
  intro _
  exact forall_congr' fun a => forall_congr' fun h => choice_iff _ _ _ _ h



theorem confirms [DecidableEq α] (j : Journal) (p : Probe α) (v)
    (ok : strict j p = some v) (a rows x z ds)
    (one : (a,Except.ok rows) ∈ review j) (m : (x,some (z,ds)) ∈ rows) :
    z.failure = none ∧ p (source j a) j.date z ds = some v := by
  obtain ⟨mem,_,w,keep,rfl⟩ := (complete_iff ..).mp ⟨_,one,m⟩
  obtain ⟨ls,y,step,h⟩ := (((strict_iff ..).mp ok).2 a mem).2 x w
  have eq := path_unique j a x z ⟨y,ls,none⟩ keep step
  subst z
  exact ⟨rfl,h⟩

theorem realized [DecidableEq α] (j : Journal) (p : Probe α) (v)
    (ok : strict j p = some v) :
    ∃ a rows x z ds, (a,Except.ok rows) ∈ review j ∧ (x,some (z,ds)) ∈ rows ∧
      z.failure = none ∧ p (source j a) j.date z ds = some v := by
  have h := (strict_iff ..).mp ok
  have ex : ∃ a, a ∈ choices j := by
    cases eq : choices j with
    | nil => exact False.elim (h.1 eq)
    | cons => exact ⟨_,List.mem_cons_self ..⟩
  obtain ⟨a,m⟩ := ex
  obtain ⟨rows,k⟩ := (ready_iff ..).mpr ((valid_iff _ _ m).mpr (h.2 a m).1)
  obtain ⟨x,z,ds,hit⟩ := (History.populated _ _ _ _ _ _ k).1
  have one := (returned_iff ..).mpr ⟨m,k⟩
  exact ⟨a,rows,x,z,ds,one,hit,confirms _ _ _ ok _ _ _ _ _ one hit⟩

def journal : Probe (List Line × List Detail.Record) := fun _ _ z ds => some (z.lines,ds)

theorem journal_iff (j ls ds) :
    strict j journal = some (ls,ds) ↔
      choices j ≠ [] ∧ ∀ a ∈ choices j, Valid j a ∧
        ∀ x ∈ History.worlds j.src, (∃ y, Finished j a x ls y) ∧ notes j a x = ds := by
  rw [strict_iff]
  simp only [journal,Option.some.injEq,Prod.mk.injEq]
  apply and_congr_right
  intro _
  apply forall_congr'; intro a
  apply forall_congr'; intro _
  apply and_congr_right; intro _
  apply forall_congr'; intro x
  apply forall_congr'; intro _
  exact ⟨fun ⟨_,y,done,rfl,eq⟩ => ⟨⟨y,done⟩,eq⟩,fun ⟨⟨y,h⟩,eq⟩ => ⟨ls,y,h,rfl,eq⟩⟩

def account (n : Name) : Probe Amount := fun s d z _ => read s z d n

def entryAt (k : Key) (ls : List Line) : Option Line :=
  match ls.filter (fun l => l.event == k) with
  | [l] => some l
  | _ => none

def record (k : Key) : Probe Line := fun _ _ z _ => entryAt k z.lines

def explanation (k : Key) : Probe Detail.Report := fun _ _ _ ds =>
  match ds.filter (fun q => q.1 == k) with
  | [(_,some r)] => some r
  | _ => none



structure Settlement where
  act : Key
  amount : Nat
  active : Amount
  passive : Amount
  deriving DecidableEq, Repr

def posting (k : Key) (u w : Name) : Probe Settlement := fun s d z _ => do
  let l ← entryAt k z.lines
  let .net i a b n := l.action | none
  if a ≠ number u ∨ b ≠ number w then none else
    let left ← read s z d u
    let right ← read s z d w
    some ⟨i,n,left,right⟩

theorem lineIds (m r p s es ls z) (walk : Admits m r p s es ls z) :
    ls.map Line.event = es.map Item.uid := by
  induction walk with
  | nil => rfl
  | next hit _ ih => simp only [List.map_cons,((row_iff ..).mp hit).2.2.1,ih]

theorem single (m r p s es ls z) (walk : Admits m r p s es ls z)
    (ord : Trace.Admissible es) (l : Line) (inside : l ∈ ls) :
    ls.filter (fun q => q.event == l.event) = [l] := by
  induction walk with
  | nil => contradiction
  | @next y e es u ls w hit tail ih =>
    cases ord with
    | cons _ _ ordered sep =>
      have other (a : Line) (mem : a ∈ ls) : u.event ≠ a.event := by
        have h := List.mem_map_of_mem Line.event mem
        rw [lineIds _ _ _ _ _ _ _ tail] at h
        obtain ⟨v,vm,eq⟩ := List.mem_map.mp h
        rw [← eq,← ((row_iff ..).mp hit).2.2.1]
        exact (sep v vm).1
      cases inside with
      | head =>
        have empty : ls.filter (fun q => q.event == l.event) = [] := by
          apply List.filter_eq_nil.mpr
          intro a am h
          exact other a am ((beq_iff_eq ..).mp h).symm
        simp [List.filter_cons,empty]
      | tail _ mem => simp [List.filter_cons,other l mem,ih ordered mem]

theorem entry_iff (m r p s es ls z) (walk : Admits m r p s es ls z)
    (ord : Trace.Admissible es) (k l) :
    entryAt k ls = some l ↔ l ∈ ls ∧ l.event = k := by
  constructor
  · intro h
    have mem : l ∈ ls.filter (fun q => q.event == k) := by
      unfold entryAt at h
      split at h
      · rename_i eq
        cases Option.some.inj h
        rw [eq]; exact List.mem_cons_self ..
      contradiction
    exact ⟨(List.mem_filter.mp mem).1, (beq_iff_eq ..).mp (List.mem_filter.mp mem).2⟩
  rintro ⟨mem,rfl⟩
  rw [entryAt,single _ _ _ _ _ _ _ walk ord l mem]

theorem extract (k u w s d z ds v) : posting k u w s d z ds = some v ↔
    (∃ l, entryAt k z.lines = some l ∧ l.action = .net v.act (number u) (number w) v.amount) ∧
    read s z d u = some v.active ∧ read s z d w = some v.passive := by
  obtain ⟨i,n,a,b⟩ := v
  cases atK : entryAt k z.lines with
  | none => simp [posting,atK]
  | some l =>
    cases step : l.action with
    | net t p q j =>
      by_cases h : p ≠ number u ∨ q ≠ number w
      · rcases h with h|h <;> simp [posting,atK,step,h]
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      cases ha : read s z d u <;> cases hb : read s z d w <;>
        simp [posting,atK,step,ha,hb,and_assoc]
    | _ => simp [posting,atK,step]

def Balance (s : Source) (z : Roll) (d : Moment) (i : Name) (v : Amount) :=
  ∃ q, query s.entries i = some q ∧ z.failure = none ∧ q.born.through d = true ∧
    chronology q = true ∧ z.ledger.money (number i) = v.1 ∧
    History.total (number i) z.lines = v.2.1 ∧ v.1 + v.2.1 + v.2.2 = q.right.b.units

theorem balance_iff (j a rows) (ok : run j a = .ok rows) (x z ds)
    (mem : (x,some (z,ds)) ∈ rows) (i v) :
    read (source j a) z j.date i = some v ↔ Balance (source j a) z j.date i v := by
  obtain ⟨m,n,t⟩ := v
  cases q : query (source j a).entries i with
  | none =>
    cases h : z.failure <;> simp [read,position,h,q,Balance]
  | some b =>
    rw [History.account_iff _ _ _ _ _ _ ok _ _ _ mem _ _ q]
    simp only [Balance,q,Option.some.injEq,exists_eq_left']



def Established (j : Journal) (a : Choice) (x : World) (z : Roll)
    (k : Key) (u w : Name) (v : Settlement) :=
  let s := source j a
  (∃ l, l.event = k ∧ Done s j.policy j.social x j.tape j.date z l v.act
    (number u) (number w) v.amount) ∧
  Balance s z j.date u v.active ∧ Balance s z j.date w v.passive

theorem posting_iff (j a x ls y k u w v) (mem : a ∈ choices j)
    (ok : Valid j a) (legal : x ∈ History.worlds j.src) (done : Finished j a x ls y) :
    posting k u w (source j a) j.date ⟨y,ls,none⟩ (notes j a x) = some v ↔
      Established j a x ⟨y,ls,none⟩ k u w v := by
  have ord : Trace.Admissible ((slice j).map action) := by
    rw [slice,← cut]; exact ok.2.1
  obtain ⟨rows,h,hit⟩ := (branch_iff j a x ⟨y,ls,none⟩ _).mpr
    ⟨(valid_iff _ _ mem).mpr ok,legal,done,rfl⟩
  rw [extract, balance_iff _ _ _ h _ _ _ hit,balance_iff _ _ _ h _ _ _ hit]
  apply and_congr_left; intro _
  apply exists_congr; intro l
  rw [← History.posted_iff _ _ _ _ _ _ h _ _ _ _ _ _ _ _ hit]
  change (entryAt k ls = some l ∧ _) ↔ _
  rw [entry_iff _ _ _ _ _ _ _ done ord]
  exact ⟨fun ⟨⟨m,t⟩,b⟩ => ⟨t,m,b⟩,fun ⟨t,m,b⟩ => ⟨⟨m,t⟩,b⟩⟩

theorem settlement_iff (j k u w v) : strict j (posting k u w) = some v ↔
    choices j ≠ [] ∧ ∀ a ∈ choices j, Valid j a ∧
      ∀ x ∈ History.worlds j.src, ∃ ls y, Finished j a x ls y ∧
        Established j a x ⟨y,ls,none⟩ k u w v := by
  rw [strict_iff]
  apply and_congr_right; intro _
  apply forall_congr'; intro a
  apply forall_congr'; intro mem
  apply and_congr_right; intro ok
  apply forall_congr'; intro x
  apply forall_congr'; intro legal
  apply exists_congr; intro ls
  apply exists_congr; intro y
  exact and_congr_right fun done => posting_iff _ _ _ _ _ _ _ _ _ mem ok legal done



def obstacle (k : Key) (why : Detail.Fault) : Probe Bool :=
  fun s d z ds => (explanation k s d z ds).map fun u => decide (why ∈ u.obstacles)

theorem strict_bridge [DecidableEq α] (j : Journal) (p : Probe α) (h : holes j = []) :
    strict j p =
      match History.review j.src j.policy j.social j.tape j.date with
      | .error _ => none
      | .ok rows => agree rows (observe j p none) := by
  have singleton : choices j = [none] := by simp [choices,domain,h]
  rw [strict,singleton]
  change agree [none] (inChoice j p) = inChoice j p none
  simp only [agree]
  cases inChoice j p none <;> rfl

theorem strict_cut [DecidableEq α] (j : Journal) (p : Probe α) (ys)
    (h : through ys j.date = slice j) :
    strict {j with tape := ys} p = strict j p := by
  have eq : holes {j with tape := ys} = holes j := congrArg (List.filterMap (gap j.src)) h
  have cs : choices {j with tape := ys} = choices j := by simp only [choices,domain,eq]
  have k (a) : run {j with tape := ys} a = run j a := History.sameCut _ _ _ _ _ _ h
  have obs (a) : observe {j with tape := ys} p a = observe j p a := by
    cases a with
    | none => rfl
    | some u => cases u; rfl
  have ic : inChoice {j with tape := ys} p = inChoice j p := by
    funext a; simp only [inChoice,k,obs]
  rw [strict,strict,cs,ic]



structure Study (α : Type) where
  initial : Except Fault Results
  domain : Domain
  completions : List (Choice × Except Fault Results)
  requests : Except Fault (Option Demand)
  confirmed : Option α

def study [DecidableEq α] (j : Journal) (p : Probe α) (r : Reach := .paired) : Study α :=
  ⟨run j none,domain j,review j,ask j r,strict j p⟩

theorem study_bridge [DecidableEq α] (j : Journal) (p : Probe α) (r) (h : holes j = []) :
    (study j p r).initial = History.review j.src j.policy j.social j.tape j.date ∧
    (study j p r).completions = [(none,(study j p r).initial)] ∧
    (study j p r).confirmed = inChoice j p none := by
  exact ⟨rfl,bridge j h,strict_bridge j p h⟩

end Dogma.Offset.Register.Audit.Catalog.Linked

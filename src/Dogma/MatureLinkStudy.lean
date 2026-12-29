import Dogma.MatureLinkTime

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Dogma.Offset.Register.Audit.Catalog.MatureLink
open Linked
variable {α : Type}

def review (j : Journal) :=
  (versions j).map fun a => (a,Linked.run (replay j a) none)



def input (j : Journal) (v : Values) := replay j (codeOf (questions j) v)

def Facts (j : Journal) (v : Values) :=
  let s := (input j v).src
  Maturity.Checked j.src j.tape j.date ∧
  Dates.Roles.Valid (basis s) (register s) (common s.entries s.bar) (j.tape.map action) j.date

theorem selected (j v) (h : Supported j) : codeOf (questions j) v ∈ versions j :=
  (versions_iff ..).mpr ⟨h,v,rfl⟩

theorem ready_iff (j v) (h : Supported j) : Linked.Ready (input j v) none ↔ Facts j v := by
  have ck := (unchanged j (codeOf (questions j) v)).2.2.2.2.2.2
  constructor
  · intro k; exact ⟨ck.mp k.1,k.2.2⟩
  rintro ⟨ok,g⟩
  refine ⟨ck.mpr ok,?_,g⟩
  intro e em
  have u := enough j _ (selected j v h) ok e em
  exact (Bool.or_eq_true ..).mpr (.inl ((Bool.or_eq_true ..).mpr (.inr u)))

theorem returned_iff (j a r) :
    (a,r) ∈ review j ↔ a ∈ versions j ∧ Linked.run (replay j a) none = r := by
  simp only [review,List.mem_map,Prod.mk.injEq]
  exact ⟨fun ⟨_,m,rfl,h⟩ => ⟨m,h⟩,fun ⟨m,h⟩ => ⟨a,m,rfl,h⟩⟩



theorem history_iff (j a w z ds) :
    (∃ rows, (a,Except.ok rows) ∈ review j ∧ (w,some (z,ds)) ∈ rows) ↔
    Supported j ∧ ∃ v, a = codeOf (questions j) v ∧ Facts j v ∧ w ∈ History.worlds j.src ∧
      Linked.path (input j v) none w z ∧ ds = notes (input j v) none w := by
  constructor
  · rintro ⟨rows,r,m⟩
    obtain ⟨mem,h⟩ := (returned_iff ..).mp r
    obtain ⟨sup,v,rfl⟩ := (versions_iff ..).mp mem
    obtain ⟨u,x,t⟩ := (branch_iff (input j v) none w z ds).mp ⟨_,h,m⟩
    exact ⟨sup,v,rfl,(ready_iff j v sup).mp u,x,t⟩
  rintro ⟨sup,v,rfl,u,x,t⟩
  obtain ⟨rs,k,m⟩ := (branch_iff (input j v) none w z ds).mpr
    ⟨(ready_iff j v sup).mpr u,x,t⟩
  exact ⟨rs,(returned_iff ..).mpr ⟨selected j v sup,k⟩,m⟩

def strict [DecidableEq α] (j : Journal) (p : Probe α) :=
  agree (versions j) fun a => inChoice (replay j a) p none



def possible [DecidableEq α] (j : Journal) (p : Probe α) (u : α) : Bool :=
  (review j).any fun ar =>
    match ar.2 with
    | .error _ => false
    | .ok rows => rows.any fun r => decide (observe (replay j ar.1) p none r = some u)

def Shows (j : Journal) (p : Probe α) (u : α) (v : Values) (w : World) :=
  ∃ ls y, Finished (input j v) none w ls y ∧
    p (input j v).src j.date ⟨y,ls,none⟩ (notes (input j v) none w) = some u

theorem possible_iff [DecidableEq α] (j : Journal) (p : Probe α) (u) :
    possible j p u = true ↔ Supported j ∧
      ∃ v, Facts j v ∧ ∃ w ∈ History.worlds j.src, Shows j p u v w := by
  rw [possible,List.any_eq_true]
  constructor
  · rintro ⟨⟨a,_|rs⟩,r,h⟩
    · contradiction
    change rs.any _ = true at h
    obtain ⟨⟨w,_|⟨⟨y,ls,_|err⟩,ds⟩⟩,m,g⟩ := List.any_eq_true.mp h
    · contradiction
    · obtain ⟨s,v,rfl,facts,x,t,rfl⟩ :=
        (history_iff ..).mp ⟨rs,r,m⟩
      exact ⟨s,v,facts,w,x,ls,y,t,of_decide_eq_true g⟩
    contradiction
  rintro ⟨s,v,g,w,x,ls,y,t,o⟩
  obtain ⟨rs,r,m⟩ := (history_iff j _ w ⟨y,ls,none⟩ _).mpr ⟨s,v,rfl,g,x,t,rfl⟩
  exact ⟨_,r,List.any_eq_true.mpr ⟨_,m,decide_eq_true o⟩⟩

theorem each_iff [DecidableEq α] (j : Journal) (p : Probe α) (u v) (s : Supported j) :
    inChoice (input j v) p none = some u ↔
      Facts j v ∧ ∀ w ∈ History.worlds j.src, Shows j p u v w := by
  rw [← ready_iff _ _ s]
  constructor
  · intro h
    cases ok : Linked.run (input j v) none with
    | error => simp [inChoice,ok] at h
    | ok rs =>
      rw [inChoice,ok] at h
      refine ⟨(Linked.ready_iff ..).mp ⟨_,ok⟩,?_⟩
      intro w m
      obtain ⟨⟨y,ls,fail⟩,hit,t⟩ := witnessed (input j v) none w rs ok m
      have g := ((agree_iff ..).mp h).2 _ hit
      cases fail with
      | some err => simp [observe] at g
      | none => exact ⟨ls,y,t,g⟩
  rintro ⟨h,all⟩
  obtain ⟨rs,ok⟩ := (Linked.ready_iff ..).mpr h
  rw [inChoice,ok,agree_iff]
  obtain ⟨⟨_,_,_,m⟩,pop⟩ := History.populated _ _ _ _ _ _ ok
  refine ⟨by intro empty; rw [empty] at m; contradiction,?_⟩
  rintro ⟨w,none|⟨z,ds⟩⟩ hit
  · exact False.elim (pop _ hit)
  obtain ⟨_,x,t,rfl⟩ := (branch_iff ..).mp ⟨_,ok,hit⟩
  obtain ⟨ls,y,g,o⟩ := all w x
  have eq := path_unique (input j v) none w z ⟨y,ls,none⟩ t g
  subst z
  exact o

theorem strict_iff [DecidableEq α] (j : Journal) (p : Probe α) (u) :
    strict j p = some u ↔ Supported j ∧
      ∀ v, Facts j v ∧ ∀ w ∈ History.worlds j.src, Shows j p u v w := by
  rw [strict,agree_iff]
  constructor
  · rintro ⟨ne,all⟩
    have s : Supported j := by
      by_cases h : eligible j = true
      · exact (eligible_iff ..).mp h
      exact False.elim (ne (if_neg h))
    exact ⟨s,fun v => (each_iff j p u v s).mp (all _ (selected _ _ s))⟩
  rintro ⟨s,all⟩
  refine ⟨?_,?_⟩
  · have m := selected j (fun _ => false) s
    intro e; rw [e] at m; contradiction
  intro a m
  obtain ⟨_,v,rfl⟩ := (versions_iff ..).mp m
  exact (each_iff j p u v s).mpr (all v)

theorem realized [DecidableEq α] (j : Journal) (p : Probe α) (u)
    (ok : strict j p = some u) : possible j p u = true := by
  obtain ⟨s,all⟩ := (strict_iff ..).mp ok
  obtain ⟨g,o⟩ := all (fun _ => false)
  obtain ⟨w,m⟩ := g.2.2.2
  exact (possible_iff ..).mpr ⟨s,_,g,w,m,o w m⟩


def hit (i : Key) (a b : Name) (l : Line) :=
  match l.action with
  | .net t r s n => decide (t = i ∧ r = number a ∧ s = number b ∧ 0 < n)
  | _ => false

def event (k i : Key) (a b : Name) : Probe Bool :=
  fun _ _ z _ => (entryAt k z.lines).map (hit i a b)

def Effect (j : Journal) (v : Values) (w : World) (z : Roll) (k i : Key) (a b : Name) :=
  ∃ l n, l.event = k ∧ 0 < n ∧
    Done (input j v).src j.policy j.social w j.tape j.date z l i (number a) (number b) n

theorem hit_iff (i a b l) : hit i a b l = true ↔
    ∃ n, 0 < n ∧ l.action = .net i (number a) (number b) n := by
  cases h : l.action <;> simp [hit,h,and_assoc,and_left_comm,and_comm]

theorem rowFacts (j v w ls y) (s : Supported j) (g : Facts j v)
    (x : w ∈ History.worlds j.src) (t : Finished (input j v) none w ls y) :
    Trace.Admissible ((slice j).map action) ∧
      ∃ rs, Linked.run (input j v) none = .ok rs ∧
        (w,some (⟨y,ls,none⟩,notes (input j v) none w)) ∈ rs := by
  refine ⟨?_,(branch_iff ..).mpr ⟨(ready_iff j v s).mpr g,x,t,rfl⟩⟩
  rw [slice,← cut]; exact g.2.1

theorem event_iff (j v w ls y k i a b u) (s : Supported j) (g : Facts j v)
    (x : w ∈ History.worlds j.src) (t : Finished (input j v) none w ls y) :
    event k i a b (input j v).src j.date ⟨y,ls,none⟩ (notes (input j v) none w) = some u ↔
    (∃ e ∈ slice j, e.uid = k) ∧ (u = true ↔ Effect j v w ⟨y,ls,none⟩ k i a b) := by
  obtain ⟨ord,rs,ok,m⟩ := rowFacts _ _ _ _ _ s g x t
  have presence : (∃ e ∈ slice j, e.uid = k) ↔ ∃ l, entryAt k ls = some l := by
    have ids : ls.map Line.event = ((slice j).map action).map Item.uid :=
      lineIds _ _ _ _ _ _ _ t
    simp only [List.map_map,Function.comp_def,fun e => (eventTime e).1] at ids
    change ls.map Line.event = (slice j).map Item.uid at ids
    rw [← List.mem_map,← ids,List.mem_map]
    apply exists_congr; intro l
    exact (entry_iff _ _ _ _ _ _ _ t ord k l).symm
  have effect : Effect j v w ⟨y,ls,none⟩ k i a b ↔
      ∃ l, entryAt k ls = some l ∧ hit i a b l = true := by
    unfold Effect
    apply exists_congr; intro l
    rw [entry_iff _ _ _ _ _ _ _ t ord,hit_iff]
    have net (n) : l ∈ ls ∧ l.action = .net i (number a) (number b) n ↔
        Done (input j v).src j.policy j.social w j.tape j.date ⟨y,ls,none⟩ l i (number a) (number b) n :=
      History.posted_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ n m
    simp only [← net]
    exact ⟨fun ⟨n,e,p,h,q⟩ => ⟨⟨h,e⟩,n,p,q⟩,fun ⟨⟨h,e⟩,n,p,q⟩ => ⟨n,e,p,h,q⟩⟩
  rw [presence,effect]
  cases h : entryAt k ls with
  | none => simp [event,h]
  | some l => cases u <;> cases eq : hit i a b l <;> simp [event,h,eq]

def Decided (j : Journal) (v : Values) (w : World) (k i : Key) (a b : Name) (u : Bool) :=
  ∃ ls y, Finished (input j v) none w ls y ∧
    (∃ e ∈ slice j, e.uid = k) ∧ (u = true ↔ Effect j v w ⟨y,ls,none⟩ k i a b)

theorem decided_iff (j v w k i a b u) (s : Supported j) (g : Facts j v)
    (x : w ∈ History.worlds j.src) :
    Shows j (event k i a b) u v w ↔ Decided j v w k i a b u := by
  apply exists_congr; intro ls
  apply exists_congr; intro y
  exact and_congr_right fun t => event_iff _ _ _ _ _ _ _ _ _ _ s g x t

theorem possibleEvent_iff (j k i a b u) :
    possible j (event k i a b) u = true ↔ Supported j ∧
      ∃ v, Facts j v ∧ ∃ w ∈ History.worlds j.src, Decided j v w k i a b u := by
  rw [possible_iff]
  apply and_congr_right; intro s
  apply exists_congr; intro v
  apply and_congr_right; intro g
  apply exists_congr; intro w
  exact and_congr_right fun x => decided_iff _ _ _ _ _ _ _ _ s g x

theorem everyEvent_iff (j k i a b u) :
    strict j (event k i a b) = some u ↔ Supported j ∧
      ∀ v, Facts j v ∧ ∀ w ∈ History.worlds j.src, Decided j v w k i a b u := by
  rw [strict_iff]
  apply and_congr_right; intro s
  apply forall_congr'; intro v
  apply and_congr_right; intro g
  apply forall_congr'; intro w
  exact forall_congr' fun x => decided_iff _ _ _ _ _ _ _ _ s g x



theorem settlement_iff (j v w k a b t) (s : Supported j) (g : Facts j v)
    (x : w ∈ History.worlds j.src) :
    Shows j (posting k a b) t v w ↔
      ∃ ls y, Finished (input j v) none w ls y ∧
        Established (input j v) none w ⟨y,ls,none⟩ k a b t := by
  apply exists_congr; intro ls
  apply exists_congr; intro y
  apply and_congr_right; intro fin
  obtain ⟨ord,rs,ok,m⟩ := rowFacts _ _ _ _ _ s g x fin
  change posting k a b (source (input j v) none) (input j v).date _ _ = _ ↔ _
  rw [extract,Linked.balance_iff _ _ _ ok _ _ _ m,Linked.balance_iff _ _ _ ok _ _ _ m]
  apply and_congr_left; intro _
  apply exists_congr; intro l
  rw [← History.posted_iff _ _ _ _ _ _ ok _ _ _ _ _ _ _ _ m]
  change (entryAt k ls = some l ∧ _) ↔ _
  rw [entry_iff _ _ _ _ _ _ _ fin ord]
  exact ⟨fun ⟨⟨h,e⟩,n⟩ => ⟨e,h,n⟩,fun ⟨e,h,n⟩ => ⟨⟨h,e⟩,n⟩⟩



def known (p : Probe Bool) : Probe Bool := fun s d z ds => (p s d z ds).map fun _ => true

def Total (j : Journal) (p : Probe Bool) := Supported j ∧
  ∀ v, Facts j v ∧ ∀ w ∈ History.worlds j.src, ∃ u, Shows j p u v w

theorem total_iff (j p) : strict j (known p) = some true ↔ Total j p := by
  rw [strict_iff]
  apply and_congr_right; intro _
  apply forall_congr'; intro v
  apply and_congr_right; intro _
  apply forall_congr'; intro w
  apply forall_congr'; intro _
  constructor
  · rintro ⟨ls,y,fin,h⟩
    unfold known at h
    cases g : p (input j v).src j.date ⟨y,ls,none⟩ (notes (input j v) none w) with
    | none => simp [g] at h
    | some u => exact ⟨u,ls,y,fin,g⟩
  rintro ⟨u,ls,y,fin,h⟩
  exact ⟨ls,y,fin,by simp [known,h]⟩

theorem against (j p u) (ok : strict j p = some u) : possible j p (!u) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨_,v,_,w,x,ls,y,t,k⟩ := (possible_iff ..).mp h
  obtain ⟨ms,z,r,g⟩ := (((strict_iff ..).mp ok).2 v).2 w x
  have eq := path_unique (input j v) none w ⟨y,ls,none⟩ ⟨z,ms,none⟩ t r
  cases eq
  have ne := Option.some.inj (g.symm.trans k)
  cases u <;> contradiction

theorem absence_iff (j p u) :
    strict j p = some u ↔ Total j p ∧ possible j p (!u) = false := by
  constructor
  · intro h
    obtain ⟨s,all⟩ := (strict_iff ..).mp h
    exact ⟨⟨s,fun v => ⟨(all v).1,fun w x => ⟨u,(all v).2 w x⟩⟩⟩,against j p u h⟩
  rintro ⟨⟨s,all⟩,no⟩
  apply (strict_iff ..).mpr
  refine ⟨s,fun v => ⟨(all v).1,?_⟩⟩
  intro w x
  obtain ⟨q,o⟩ := (all v).2 w x
  by_cases e : q = u
  · exact e ▸ o
  have neg : q = !u := by cases u <;> cases q <;> first | rfl | contradiction
  have h := (possible_iff j p (!u)).mpr ⟨s,v,(all v).1,w,x,neg ▸ o⟩
  rw [no] at h; contradiction

inductive Status where
  | necessary | impossible | varies | incomplete | incompatible | outside
  deriving Repr, DecidableEq



def conflict : Except Fault Results → Bool
  | .error (.hearing .assumptions) => true
  | .error (.hearing (.statements fs)) => fs.any fun f => f.2 == .incompatible
  | .ok rs => rs.any fun r => r.2.any fun z =>
      z.2.any fun d => d.2.any fun q => q.right == .conflict
  | _ => false

def status (j : Journal) (p : Probe Bool) : Status :=
  match strict j p with
  | some true => .necessary
  | some false => .impossible
  | none =>
    if !eligible j then .outside
    else if (review j).any (fun r => conflict r.2) then .incompatible
    else if strict j (known p) = some true then .varies
    else .incomplete

theorem impossible_iff (j p) :
    status j p = .impossible ↔ Total j p ∧ possible j p true = false := by
  refine Iff.trans ?_ (absence_iff j p false)
  unfold status
  cases strict j p with
  | some u => cases u <;> simp
  | none => repeat' first | contradiction | split | simp

theorem necessary_iff (j p) :
    status j p = .necessary ↔ Total j p ∧ possible j p false = false := by
  refine Iff.trans ?_ (absence_iff j p true)
  unfold status
  cases strict j p with
  | some u => cases u <;> simp
  | none => repeat' first | contradiction | split | simp

theorem splitWitnesses (j p) (h : status j p = .varies) :
    Total j p ∧ possible j p true = true ∧ possible j p false = true := by
  have pair : strict j p = none ∧ strict j (known p) = some true := by
    unfold status at h
    split at h <;> try contradiction
    rename_i eq
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    exact ⟨eq,by assumption⟩
  have full := (total_iff ..).mp pair.2
  have witness (v) : possible j p (!v) = true := by
    cases a : possible j p (!v) with
    | true => rfl
    | false =>
      have q := (absence_iff j p v).mpr ⟨full,a⟩
      rw [pair.1] at q; contradiction
  exact ⟨full,witness false,witness true⟩



def contexts (j : Journal) (b : Bond) :=
  assignments ((questions j).filter fun c => decide (c ≠ b))

def compare (j : Journal) (b : Bond) (r : Reach) : Except Fault (Option Linked.Demand) :=
  match Linked.run j (some (b,false)),Linked.run j (some (b,true)) with
  | .error f,_ => .error f
  | _,.error f => .error f
  | .ok _,.ok _ =>
    .ok (if j.policy.law.view.early = .whenReceived then some (collect j b r) else none)

def survey (j : Journal) (r : Reach) :=
  if eligible j then (questions j).map fun b =>
    (b,(contexts j b).map fun a => (a,compare (replay j a) b r))
  else []

theorem compare_iff (j b r d) : compare j b r = .ok (some d) ↔
    Ready j (some (b,false)) ∧ Ready j (some (b,true)) ∧
    j.policy.law.view.early = .whenReceived ∧ collect j b r = d := by
  rw [compare,← Linked.ready_iff,← Linked.ready_iff]
  cases h : Linked.run j (some (b,false)) <;> cases k : Linked.run j (some (b,true)) <;>
    simp [h,k]

theorem unique_filter (bs : List Bond) (f : Bond → Bool) (h : Unique bs) :
    Unique (bs.filter f) := by
  induction bs with
  | nil => exact True.intro
  | cons b bs ih =>
    rw [List.filter_cons]; split
    · exact ⟨fun m => h.1 (List.mem_filter.mp m).1,ih h.2⟩
    exact ih h.2

theorem contexts_iff (j b a) : a ∈ contexts j b ↔
    ∃ v, a = codeOf ((questions j).filter fun c => decide (c ≠ b)) v :=
  assignments_iff _ _ (unique_filter _ _ (unique_keys _))

theorem lastQuestion (j b a) (sup : Supported j) (ctx : a ∈ contexts j b) :
    ∀ c, Need (replay j a) c → c = b := by
  obtain ⟨v,rfl⟩ := (contexts_iff ..).mp ctx
  let bs := (questions j).filter fun c => decide (c ≠ b)
  let ans := codeOf bs v
  rintro c ⟨e,m,k,w,q,g,msg,cp,fd,rfl,miss,late⟩
  change (j.src.acts q.act).map (sign ans) = some g at fd
  cases orig : j.src.acts q.act with
  | none => simp [orig] at fd
  | some f =>
    simp only [orig,Option.map,Option.some.injEq] at fd
    subst g
    have eq : (sign ans f).d.passive.b = f.d.passive.b := by
      cases x : pick ans f.d.passive.b <;> cases y : quiet f.d.passive.b f <;>
        simp [sign,x,mark,y,toggle]
    have before : skip j.policy e f ≠ true := by
      have hh : skip j.policy e (sign ans f) = skip j.policy e f := by
        cases x : pick ans f.d.passive.b <;> cases y : quiet f.d.passive.b f <;>
          simp [sign,x,mark,y] <;> rfl
      rw [← hh,Ne,skip_iff _ _ _ q]
      exact late
    change (find (j.src.entries.map (supply ans))
      (number (id (sign ans f).d.passive.b))).bind Entry.setting = none at miss
    rw [find_map,eq] at miss
    have empty : (query j.src.entries (id f.d.passive.b)).bind Entry.setting = none := by
      unfold query
      cases u : find j.src.entries (number (id f.d.passive.b)) with
      | none => rfl
      | some z =>
        cases t : z.setting with
        | none => exact t
        | some val =>
          cases p : pick ans z.right.b <;> simp [u,supply,p,put,t] at miss
    have h : f.d.passive.b ∈ questions j := (question_iff ..).mpr
      ⟨e,m,k,w,q,f,msg,cp,orig,rfl,empty,by rw [← skip_iff]; exact before⟩
    rw [eq]
    by_cases ne : f.d.passive.b = b
    · exact ne
    have ins : f.d.passive.b ∈ bs := List.mem_filter.mpr ⟨h,decide_eq_true ne⟩
    obtain ⟨⟨z,u,t,n⟩,_⟩ := sup f ((holes_iff ..).mpr ⟨e,m,⟨k,w,q,msg,cp,orig⟩,empty⟩)
    unfold query at u
    simp [u,supply,ans,pick_code,t,ins,put,n] at miss

theorem affects_iff (j b r w e) (only : ∀ c, Need j c → c = b)
    (mode : j.policy.law.view.early = .whenReceived) (m : e ∈ slice j) :
    affects j b r w e = true ↔ Depends j b r w e := by
  have any {β : Type} (u : Option β) (p : β → Bool) :
      u.any p = true ↔ ∃ t, u = some t ∧ p t = true := by cases u <;> simp [Option.any]
  cases msg : e.what with
  | payment => simp [affects,Depends,msg]
  | delivery k who =>
    simp only [affects,msg,any]
    constructor
    · rintro ⟨c,cp,f,g,t⟩
      obtain ⟨⟨u,l,q,h,copy,fd⟩,miss⟩ := (gap_iff ..).mp g
      cases (Row.delivery.inj (msg.symm.trans h)).1
      cases Option.some.inj (cp.symm.trans copy)
      have late := (Bool.and_eq_true ..).mp ((Bool.and_eq_true ..).mp t).1
      have key := only f.d.passive.b
        ⟨e,m,k,who,c,f,msg,cp,fd,rfl,miss,fun z => by
          have a := (due_iff ..).mpr z.2
          simp [a] at late⟩
      rw [key] at miss
      exact ⟨k,who,c,f,msg,cp,fd,key,miss,(test_iff _ _ _ _ _ _ _ mode).mp t⟩
    rintro ⟨l,u,c,f,h,cp,fd,key,miss,t⟩
    cases (Row.delivery.inj (msg.symm.trans h)).1
    exact ⟨c,cp,f,(gap_iff ..).mpr ⟨⟨_,_,_,msg,cp,fd⟩,by rwa [key]⟩,
      (test_iff _ _ _ _ _ _ _ mode).mpr t⟩

theorem requests_iff (j b a r d i) (sup : Supported j) (ctx : a ∈ contexts j b)
    (ok : compare (replay j a) b r = .ok (some d)) :
    i ∈ d.deliveries ↔ ∃ e ∈ slice j, e.uid = i ∧
      ∃ w ∈ History.worlds j.src, Depends (replay j a) b r w e := by
  obtain ⟨_,_,mode,rfl⟩ := (compare_iff ..).mp ok
  have h := lastQuestion j b a sup ctx
  simp only [collect,ids_iff,List.any_eq_true]
  constructor
  · rintro ⟨e,m,⟨w,x,t⟩,uid⟩
    exact ⟨e,m,uid,w,x,(affects_iff _ _ _ _ _ h mode m).mp t⟩
  rintro ⟨e,m,uid,w,x,t⟩
  exact ⟨e,m,⟨w,x,(affects_iff _ _ _ _ _ h mode m).mpr t⟩,uid⟩

structure Study (β : Type) where
  initial : Except Fault Results
  supported : Bool
  fields : List Bond
  completions : List (Answers × Except Fault Results)
  requests : List (Bond × List (Answers × Except Fault (Option Linked.Demand)))
  confirmed : Option β

def study [DecidableEq α] (j : Journal) (p : Probe α) (r : Reach := .paired) : Study α :=
  ⟨Linked.run j none,eligible j,questions j,review j,survey j r,strict j p⟩

theorem gapOfNeed (j b) (n : Need j b) : ∃ f ∈ holes j, f.d.passive.b = b := by
  obtain ⟨e,m,k,who,c,f,msg,cp,fd,rfl,miss,_⟩ := n
  exact ⟨f,(holes_iff ..).mpr ⟨e,m,⟨k,who,c,msg,cp,fd⟩,miss⟩,rfl⟩

theorem noQuestions (j) (n : ∀ b, ¬ Need j b) : questions j = [] := by
  cases q : questions j with
  | nil => rfl
  | cons b bs =>
    have m : b ∈ questions j := q.symm ▸ List.mem_cons_self ..
    exact False.elim (n b ((question_iff ..).mp m))

theorem knownBridge [DecidableEq α] (j : Journal) (p : Probe α) (h : holes j = []) :
    review j = [([],History.review j.src j.policy j.social j.tape j.date)] ∧
    strict j p = Linked.strict j p := by
  have q : questions j = [] := by
    apply noQuestions
    intro b n
    obtain ⟨f,m,_⟩ := gapOfNeed _ _ n
    rw [h] at m; contradiction
  have v : versions j = [[]] := by simp [versions,eligible,h,q,assignments]
  have c : choices j = [none] := by simp [choices,domain,h]
  simp only [review,strict,Linked.strict,v,c,List.map_cons,List.map_nil,replay_nil,agree,List.all]
  exact ⟨rfl,trivial⟩

theorem sharedData (j b) (h : domain j = .shared b) :
    Supported j ∧ (∀ c, Need j c → c = b) ∧ OpenField j b := by
  obtain ⟨ne,field,all⟩ := (shared_iff ..).mp h
  have s : Supported j := by
    intro f m
    obtain ⟨e,k⟩ := all f m
    exact ⟨by rw [e]; exact field,k⟩
  refine ⟨s,?_,openField j b s ?_⟩
  · intro c n
    obtain ⟨f,m,rfl⟩ := gapOfNeed _ _ n
    exact (all f m).1
  cases e : holes j with
  | nil => exact False.elim (ne e)
  | cons f fs =>
    have m : f ∈ holes j := e.symm ▸ List.mem_cons_self ..
    exact ⟨f,List.mem_cons_self ..,(all f m).1⟩

theorem singleQuestion (j b) (only : ∀ c, Need j c → c = b) (n : Need j b) :
    questions j = [b] := by
  have u : Unique (questions j) := unique_keys _
  have m := (question_iff ..).mpr n
  have all := fun c h => only c ((question_iff ..).mp h)
  cases q : questions j with
  | nil => rw [q] at m; contradiction
  | cons c cs =>
    rw [q] at u
    have eq := all c (by rw [q]; exact List.mem_cons_self ..)
    subst c
    cases cs with
    | nil => rfl
    | cons a rest =>
      have eq := all a (by rw [q]; exact List.Mem.tail _ (List.mem_cons_self ..))
      subst a
      exact False.elim (u.1 (List.mem_cons_self ..))

theorem sharedBridge [DecidableEq α] (j : Journal) (p : Probe α) (b r)
    (h : domain j = .shared b) (n : Need j b) :
    strict j p = Linked.strict j p ∧
    survey j r = [(b,[([],Linked.ask j r)])] ∧
    review j = [([(b,false)],Linked.run j (some (b,false))),
                ([(b,true)],Linked.run j (some (b,true)))] := by
  obtain ⟨s,only,_⟩ := sharedData _ _ h
  have ok := (eligible_iff ..).mpr s
  have q := singleQuestion j b only n
  have v : versions j = [[(b,false)],[(b,true)]] := by rw [versions,if_pos ok,q]; rfl
  have ctx : contexts j b = [[]] := by simp [contexts,q,assignments]
  have c : choices j = [some (b,false),some (b,true)] := by rw [choices,h]
  have a : compare j b r = Linked.ask j r := by rw [Linked.ask,h]; rfl
  simp only [strict,Linked.strict,review,survey,if_pos ok,q,v,c,ctx,
    List.map_cons,List.map_nil,replay_nil,replay_one,a,agree,List.all]
  repeat' first | apply And.intro | trivial | rfl



def Stable (p : Probe α) := ∀ s b x d z ds, p (fill s b x) d z ds = p s d z ds

theorem accountStable (i) : Stable (account i) := by
  intro s b x d z _
  simp only [account,read,samePosition]

theorem postingStable (k a b) : Stable (posting k a b) := by
  intro s c x d z _
  simp only [posting,read,samePosition]

theorem sharedStrict [DecidableEq α] (j : Journal) (p : Probe α) (b)
    (stable : Stable p) (h : domain j = .shared b) :
    strict j p = Linked.strict j p := by
  by_cases n : Need j b
  · exact (sharedBridge j p b .paired h n).1
  obtain ⟨s,only,field⟩ := sharedData _ _ h
  have q := noQuestions j (fun c t => n ((only c t) ▸ t))
  have v : versions j = [[]] := by rw [versions,if_pos ((eligible_iff ..).mpr s),q]; rfl
  obtain ⟨r,u,_,l⟩ := field.1
  have term := (omitted_iff j b (by simp [u,l])).mp (by simp [q])
  have one (x : Bool) : inChoice j p (some (b,x)) = inChoice j p none := by
    have runs : Linked.run j (some (b,x)) = Linked.run j none := matureHistory j b x term field
    have obs : observe j p (some (b,x)) = observe j p none := by
      funext z
      simp only [observe,source,stable j.src b x]
    simp only [inChoice,runs,obs]
  have c : choices j = [some (b,false),some (b,true)] := by rw [choices,h]
  simp only [strict,Linked.strict,v,c,agree,List.all,replay_nil,one]
  cases inChoice j p none <;> simp [List.all]

theorem laterCut (j b d) (after : j.date.through d = true) (old : b ∈ questions j) :
    b ∈ questions {j with date := d} := by
  obtain ⟨e,m,t⟩ := (question_iff ..).mp old
  obtain ⟨inside,before⟩ := List.mem_filter.mp m
  refine (question_iff ..).mpr ⟨e,List.mem_filter.mpr ⟨inside,?_⟩,t⟩
  change e.time.through d = true
  rw [Moment.through_iff] at before after ⊢
  omega

theorem maturityAfterAnswers (j a b x) (m : a ∈ versions j) (field : OpenField j b)
    (notAsked : b ∉ questions j) :
    Linked.run (replay j a) (some (b,x)) = Linked.run (replay j a) none := by
  obtain ⟨r,q,t,miss⟩ := field.1
  have term := (omitted_iff j b (by simp [q,miss])).mp notAsked
  have noneB := silent j a b m (fun n => notAsked ((question_iff ..).mpr n))
  have same : ∀ e ∈ slice j, ∀ k who c f, e.what = .delivery k who →
      j.src.copies k = some c → (replay j a).src.acts c.act = some f →
      id f.d.passive.b = id b → j.src.acts c.act = some f := by
    intro e em k who c f msg cp fd key
    change (j.src.acts c.act).map (sign a) = some f at fd
    cases orig : j.src.acts c.act with
    | none => simp [orig] at fd
    | some g =>
      simp only [orig,Option.map,Option.some.injEq] at fd
      subst f
      have eq : (sign a g).d.passive.b = g.d.passive.b := by
        cases p : pick a g.d.passive.b <;> cases u : quiet g.d.passive.b g <;>
          simp [sign,p,mark,u,toggle]
      rw [eq] at key
      have h := field.2 e em k who c g msg cp orig key
      rw [noneB.2 g (of_decide_eq_true h).1]
  apply matureHistory
  · intro e em k who c f msg cp fd eq
    exact term e em k who c f msg cp (same _ em _ _ _ _ msg cp fd (congrArg id eq)) eq
  refine ⟨⟨r,?_,t,miss⟩,?_⟩
  · unfold query at *
    simp only [replay,find_map,q,Option.map,noneB.1 r t]
  intro e em k who c f msg cp fd key
  exact field.2 _ em _ _ _ _ msg cp (same _ em _ _ _ _ msg cp fd key) key




theorem contextVersion (j b a) (s : Supported j) (q : b ∈ questions j)
    (ctx : a ∈ contexts j b) (x : Bool) :
    ∃ t ∈ versions j, pick t b = some x ∧ (∀ c, c ≠ b → pick t c = pick a c) ∧
      (replay j t).src = fill (replay j a).src b x ∧
      (t,Linked.run (replay j a) (some (b,x))) ∈ review j := by
  obtain ⟨v,rfl⟩ := (contexts_iff ..).mp ctx
  let w : Values := fun c => if c = b then x else v c
  let t := codeOf (questions j) w
  let u := codeOf ((questions j).filter fun c => decide (c ≠ b)) v
  have mem : t ∈ versions j := selected j w s
  have yes : pick t b = some x := by simp [t,pick_code,w,q]
  have no : pick u b = none := by simp [u,pick_code,List.mem_filter]
  have other (c) (ne : c ≠ b) : pick t c = pick u c := by
    simp [t,u,pick_code,w,ne,List.mem_filter]
  have data (r) : supply t r = put b x (supply u r) := by
    by_cases h : r.right.b = b
    · simp [supply,h,yes,no]
    rw [supply,other _ h]
    have k : (supply u r).right.b ≠ b := by rw [(title_supply ..).1]; exact h
    rw [show put b x (supply u r) = supply u r from if_neg (fun g => k g.1)]
    rfl
  have paper (f) : sign t f = mark b x (sign u f) := by
    by_cases h : f.d.passive.b = b
    · simp [sign,h,yes,no]
    have k : (sign u f).d.passive.b = f.d.passive.b := by
      cases z : pick u f.d.passive.b <;> cases y : quiet f.d.passive.b f <;>
        simp [sign,z,mark,y,toggle]
    have ne : quiet b (sign u f) ≠ true := fun g => h (k.symm.trans (of_decide_eq_true g).1)
    rw [mark,if_neg ne,sign,other _ h]
    rfl
  have eq : (replay j t).src = fill (replay j u).src b x := by
    have rows : j.src.entries.map (supply t) =
        (j.src.entries.map (supply u)).map (put b x) := by
      rw [List.map_map]
      exact map_eq _ _ _ (fun r _ => data r)
    have fs : (fun i => (j.src.acts i).map (sign t)) =
        (fun i => ((j.src.acts i).map (sign u)).map (mark b x)) := by
      funext i
      cases j.src.acts i <;> simp [paper]
    simp only [replay,fill,rows,fs]
  refine ⟨t,mem,yes,other,eq,(returned_iff ..).mpr ⟨mem,?_⟩⟩
  rw [Linked.run,Linked.run,source,source,eq]
  rfl

theorem survey_iff (j r b a d) :
    (∃ ps, (b,ps) ∈ survey j r ∧ (a,d) ∈ ps) ↔
    Supported j ∧ Need j b ∧ a ∈ contexts j b ∧ compare (replay j a) b r = d := by
  rw [← eligible_iff,← question_iff]
  unfold survey
  by_cases ok : eligible j = true
  · simp only [if_pos ok,List.mem_map,Prod.mk.injEq]
    constructor
    · rintro ⟨_,⟨_,h,rfl,rfl⟩,m⟩
      obtain ⟨_,ha,rfl,rfl⟩ := List.mem_map.mp m
      exact ⟨ok,h,ha,rfl⟩
    rintro ⟨_,h,ha,rfl⟩
    exact ⟨_,⟨b,h,rfl,rfl⟩,List.mem_map.mpr ⟨a,ha,rfl⟩⟩
  simp [ok]

theorem actFacts (j a i f) (m : j.src.acts i = some f) :
    ∃ g, (replay j a).src.acts i = some g ∧ g.d.notice = f.d.notice ∧
      g.d.active = f.d.active ∧ g.bornActive = f.bornActive ∧ g.bornPassive = f.bornPassive ∧
      Dates.Roles.title g.d.passive = Dates.Roles.title f.d.passive ∧
      ∀ c e, initial j.policy.law (stamped g c e) e.time =
        initial j.policy.law (stamped f c e) e.time := by
  refine ⟨sign a f,by simp [replay,m],?_⟩
  cases p : pick a f.d.passive.b <;> cases q : quiet f.d.passive.b f <;>
    simp only [sign,p,mark,q,if_true,if_false,Bool.false_eq_true] <;>
    repeat' first | constructor | rfl | intro x

end Dogma.Offset.Register.Audit.Catalog.MatureLink

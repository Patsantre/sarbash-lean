import Dogma.AnswerSeriesLedger



set_option autoImplicit false
namespace Dogma.Secondary.AnswerSeries
open Means Means.Instant Offset
open Means.Instant.Several (Outcome Remaining used)
open Means.Instant.Several.ExtraSource (Sheet)
open Means.Instant.SeparateActs
open AnswerTurn (Effect)

structure Row where
  sheet : Sheet
  ledger : Register.Ledger
  result : Outcome

def calculate (p : Effect) (v : Means.Reading) (i : Input) (q : Sheet) :=
  let j := version i q
  (prepare j).map fun pair =>
    Row.mk q pair.2 (report v j (AnswerTurn.gate p (packet i)) pair.2)

private def collect : List (Option Row) → Option (List Row)
  | [] => some []
  | none::_ => none
  | some r::xs => (collect xs).map (List.cons r)

private theorem total (xs : List (Option Row)) :
    (∃ rows, collect xs=some rows) ↔ ∀ y ∈ xs, ∃ r, y=some r := by
  induction xs with
  | nil => simp [collect]
  | cons a xs ih =>
    cases a with
    | none => simp [collect]
    | some r =>
      rw [List.forall_mem_cons,and_iff_right (show ∃ x, some r=some x from ⟨r,rfl⟩),←ih]
      cases h : collect xs <;> simp [collect,h]

private theorem member {xs : List (Option Row)} {rs : List Row}
    (h : collect xs=some rs) (r : Row) : r ∈ rs ↔ some r ∈ xs := by
  induction xs generalizing rs with
  | nil => simp [collect] at h; simp [←h]
  | cons a xs ih =>
    cases a with
    | none => contradiction
    | some x =>
      obtain ⟨ys,k,rfl⟩ := Option.map_eq_some'.mp h
      simp [ih k]

def review (p : Effect) (v : Means.Reading) (i : Input) : Option (List Row) :=
  if signed i && Several.ExtraSource.ready (book i).acts.file then
    collect ((EvidenceBook.sheets (book i)).map (calculate p v i))
  else none

def Complete (i : Input) := Signed i ∧ EvidenceBook.Complete (book i)

variable {p : Effect} {v : Means.Reading} {i : Input} {rs : List Row}

theorem review_iff (p v i) : (∃ rs, review p v i=some rs) ↔ Complete i := by
  simp only [review,
    Complete,EvidenceBook.Complete]
  split
  · rename_i h
    simp only [Bool.and_eq_true,signed_iff,Several.ExtraSource.ready_iff] at h
    rw [total,and_iff_right h.1,and_iff_right h.2]
    constructor
    · intro all q f
      obtain ⟨_,k⟩ := all _ (List.mem_map.mpr ⟨q,(EvidenceBook.sheets_iff ..).mpr f,rfl⟩)
      obtain ⟨⟨n,s⟩,b,_⟩ := Option.map_eq_some'.mp k
      exact ⟨n,s,(prepare_iff ..).mp b⟩
    · intro every y m
      obtain ⟨q,f,rfl⟩ := List.mem_map.mp m
      obtain ⟨n,s,b⟩ := every _ ((EvidenceBook.sheets_iff ..).mp f)
      exact ⟨_,Option.map_eq_some'.mpr ⟨(n,s),(prepare_iff ..).mpr b,rfl⟩⟩
  · rename_i h
    simp only [Bool.and_eq_true,signed_iff,Several.ExtraSource.ready_iff] at h
    simp
    exact fun k l => False.elim (h ⟨k,l⟩)



theorem gap_iff (p v i) :
    review p v i=none ↔ ¬Signed i ∨ EvidenceBook.covered v (book i)=false := by
  have no : review p v i=none ↔ ¬∃ rs, review p v i=some rs := by
    cases review p v i <;> simp
  rw [no,review_iff,Complete,← EvidenceBook.covered_iff v]
  cases EvidenceBook.covered v (book i) <;> simp

theorem review_single {q : Sheet} {n : Nat} {s : Register.Ledger}
    (h : Branch p i q n s) (one : EvidenceBook.sheets (book i)=[q]) (v : Means.Reading) :
    review p v i=some [⟨q,s,report v (version i q) n s⟩] := by
  obtain ⟨a,k⟩ := h.basis
  rw [review,(signed_iff _).mpr h.checked,(Several.ExtraSource.ready_iff _).mpr h.prepared,
    one,List.map_cons,calculate]
  simp only [(prepare_iff ..).mpr k,h.gate]
  rfl

theorem row_iff (ok : review p v i=some rs) (q : Sheet) (s : Register.Ledger) (r : Outcome) :
    Row.mk q s r ∈ rs ↔
      ∃ n, Branch p i q n s ∧ report v (version i q) n s=r := by
  have c := (review_iff p v i).mp ⟨rs,ok⟩
  unfold review at ok
  split at ok
  · rw [member ok,List.mem_map]
    constructor
    · rintro ⟨u,m,k⟩
      obtain ⟨⟨a,b⟩,h,l⟩ := Option.map_eq_some'.mp k
      cases l
      exact ⟨_,⟨c.1,(AnswerTurn.extent_iff _ _ _ c.1.1).mp rfl,c.2.1,
        a,(EvidenceBook.sheets_iff ..).mp m,(prepare_iff ..).mp h⟩,rfl⟩
    · rintro ⟨n,b,rfl⟩
      obtain ⟨old,m,h⟩ := b.original
      exact ⟨q,(EvidenceBook.sheets_iff ..).mpr m,Option.map_eq_some'.mpr
        ⟨(old,s),(prepare_iff ..).mpr h,by rw [b.gate]⟩⟩
  · contradiction



theorem legacy (ok : review .keep v i=some rs) (one : (packet i).more=[])
    (q : Sheet) (r : Outcome) :
    (∃ s, Row.mk q s r ∈ rs) ↔ (q,some r) ∈ EvidenceBook.table v (book i) := by
  have c := (review_iff _ _ _).mp ⟨rs,ok⟩
  have eq (a s) (b : Basis (version i q) a s) : AnswerTurn.gate .keep (packet i)=a := by
    have f := Correspondence.original .primary .receipt _ c.1.1 one
    rw [Correspondence.preliminary,if_pos ((Correspondence.fit ..).mpr c.1.1),
      Option.some.injEq] at f
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,e⟩ := b.heard
    exact f.trans e
  rw [EvidenceBook.row_iff]
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨n,b,rfl⟩ := (row_iff ok ..).mp h
    obtain ⟨a,k⟩ := b.original
    exact ⟨a,s,k,by rw [←eq a s k.2,b.gate]; rfl⟩
  · rintro ⟨n,s,k,rfl⟩
    exact ⟨s,(row_iff ok ..).mpr ⟨n,
      ⟨c.1,(AnswerTurn.extent_iff _ _ _ c.1.1).mp (eq n s k.2),c.2.1,n,k⟩,rfl⟩⟩



theorem fields_iff (ok : review p v i=some rs) (q : Sheet) (s : Register.Ledger)
    (cash net left n m x z : Nat) :
    (∃ r, Row.mk q s r ∈ rs ∧ r.cash=cash ∧ r.net=net ∧ r.left=left ∧
      r.gate=n ∧ r.available=m ∧ r.unpaidPart.has x ∧
      min i.story.relation.bound (access v x r.available)=z ∧ r.limits.allows z=true) ↔
    let j := version i q
    Branch p i q n s ∧ s.money j.file.main.b.key=cash ∧ s.offset j.file.main.b.key=net ∧
      left+(cash+net)=j.file.main.b.units ∧
      (Plan j s m ∧ ∀ k, Plan j s k → k ≤ m) ∧
      Remaining j.file n s x ∧ min i.story.relation.bound (access v x m)=z := by
  constructor
  · rintro ⟨r,mem,hc,hn,hl,hg,hm,hx,eq,_⟩
    obtain ⟨a,b,rfl⟩ := (row_iff ok ..).mp mem
    simp only [SeparateActs.report,Several.output] at hc hn hl hg hm hx
    subst cash net left n m
    obtain ⟨_,k⟩ := b.basis
    exact ⟨b,rfl,rfl,(conservation k).1,(greatest ..).mp rfl,
      (unpaid_iff _ _ _ _ b.bounds.1 b.bounds.2).mp hx,eq⟩
  · rintro ⟨b,rfl,rfl,l,maximal,hx,eq⟩
    obtain ⟨_,k⟩ := b.basis
    have top := (greatest ..).mpr maximal
    subst m
    exact ⟨_,(row_iff ok ..).mpr ⟨n,b,rfl⟩,rfl,rfl,
      Nat.add_right_cancel ((conservation k).1.trans l.symm),rfl,rfl,
      (unpaid_iff _ _ _ _ b.bounds.1 b.bounds.2).mpr hx,eq,
      (limits_iff v b _).mpr ⟨x,hx,eq⟩⟩

def possible (p : Effect) (v : Means.Reading) (i : Input) (z : Nat) :=
  (review p v i).map fun rows => rows.any fun a => a.result.limits.allows z

def ask (p : Effect) (v : Means.Reading) (i : Input) : Option Evidence :=
  (review p v i).map fun rows =>
    Evidence.conclude (rows.bind fun a => ends a.result.limits) (answerAt i.cut.demand.what.amount)

theorem possible_iff (p v i z) :
    possible p v i z=some true ↔ Complete i ∧
      ∃ q n s x, Branch p i q n s ∧ Remaining (version i q).file n s x ∧
        min i.story.relation.bound (access v x (maximum (version i q) s))=z := by
  rw [possible,Option.map_eq_some']
  constructor
  · rintro ⟨rs,ok,a⟩
    obtain ⟨⟨q,s,r⟩,m,l⟩ := List.any_eq_true.mp a
    obtain ⟨n,b,rfl⟩ := (row_iff ok ..).mp m
    exact ⟨(review_iff ..).mp ⟨rs,ok⟩,q,n,s,by
      obtain ⟨x,u,k⟩ := (limits_iff v b _).mp l
      exact ⟨x,b,u,k⟩⟩
  · rintro ⟨c,q,n,s,x,b,h,k⟩
    obtain ⟨rs,ok⟩ := (review_iff p v i).mpr c
    exact ⟨rs,ok,List.any_eq_true.mpr
      ⟨_,(row_iff ok ..).mpr ⟨n,b,rfl⟩,(limits_iff v b _).mpr ⟨x,h,k⟩⟩⟩

def ReplyAt (p : Effect) (v : Means.Reading) (i : Input) (a : Bool) : Prop :=
  ∃ q n s x, Branch p i q n s ∧ Remaining (version i q).file n s x ∧
    (a=true ↔ Allowed v (version i q) s x i.cut.demand.what.amount)

theorem answers {e : Evidence} (ok : ask p v i=some e) (a : Bool) :
    e.allows a=true ↔ ReplyAt p v i a := by
  obtain ⟨rs,h,rfl⟩ := Option.map_eq_some'.mp ok
  rw [Evidence.conclude_iff]
  have step {q n s} (b : Branch p i q n s) (x : Nat) :
      answerAt i.cut.demand.what.amount
        (min i.story.relation.bound (access v x (maximum (version i q) s)))=a ↔
      (a=true ↔ Allowed v (version i q) s x i.cut.demand.what.amount) := by
    obtain ⟨_,u⟩ := b.basis
    have pos : 0<i.cut.demand.what.amount := u.verified.link.2.2.2.2.2.2.1
    rw [allowed_iff _ _ _ _ _ pos]
    cases a <;> simp [answerAt] <;> rfl
  constructor
  · rintro ⟨z,l,y⟩
    obtain ⟨⟨q,s,r⟩,m,j⟩ := Joint.collect.mp l
    obtain ⟨n,b,rfl⟩ := (row_iff h ..).mp m
    obtain ⟨_,t,w⟩ := (ends_iff ..).mp ⟨z,j,y⟩
    obtain ⟨x,u,rfl⟩ := (limits_iff v b _).mp t
    exact ⟨q,n,s,x,b,u,(step b _).mp w⟩
  · rintro ⟨q,n,s,x,b,u,k⟩
    obtain ⟨z,l,y⟩ := (ends_iff ..).mpr
      ⟨_,(limits_iff v b _).mpr ⟨x,u,rfl⟩,(step b _).mpr k⟩
    exact ⟨z,Joint.collect.mpr ⟨_,(row_iff h ..).mpr ⟨n,b,rfl⟩,l⟩,y⟩

theorem ask_iff (p v i e) :
    ask p v i=some e ↔ Complete i ∧ ∀ a, e.allows a=true ↔ ReplyAt p v i a := by
  constructor
  · intro ok
    obtain ⟨rs,h,_⟩ := Option.map_eq_some'.mp ok
    exact ⟨(review_iff ..).mp ⟨rs,h⟩,answers ok⟩
  · rintro ⟨c,f⟩
    obtain ⟨rs,h⟩ := (review_iff p v i).mpr c
    obtain ⟨k,g⟩ : ∃ k, ask p v i=some k := ⟨_,Option.map_eq_some'.mpr ⟨_,h,rfl⟩⟩
    have x := (answers g true).trans (f true).symm
    have y := (answers g false).trans (f false).symm
    rw [g]
    cases k <;> cases e <;> first | rfl | (revert x y; decide)

theorem conflict_iff (p v i) :
    ask p v i=some .conflict ↔ Complete i ∧ ¬∃ q, EvidenceBook.Fits (book i) q := by
  rw [ask_iff]
  apply and_congr_right
  intro c
  constructor
  · rintro g ⟨q,f⟩
    obtain ⟨a,s,b⟩ := c.2.2 q f
    let n := AnswerTurn.gate p (packet i)
    have t : Branch p i q n s :=
      ⟨c.1,(AnswerTurn.extent_iff _ _ _ c.1.1).mp rfl,c.2.1,a,f,b⟩
    let x := n - used (version i q).file s
    have u : Remaining (version i q).file n s x := (live _ _ _ 0 t.bounds.1 t.bounds.2).1
    by_cases h : Allowed v (version i q) s x i.cut.demand.what.amount
    · have z := (g true).mpr ⟨q,n,s,x,t,u,iff_of_true rfl h⟩
      contradiction
    · have z := (g false).mpr ⟨q,n,s,x,t,u,iff_of_false Bool.false_ne_true h⟩
      contradiction
  · intro bad a
    constructor
    · intro no
      cases a <;> contradiction
    · rintro ⟨q,_,_,_,b,_⟩
      obtain ⟨_,m,_⟩ := b.original
      exact False.elim (bad ⟨q,m⟩)




def offers (i : Input) (a : Row) :=
  let j := version i a.sheet
  j.file.inventory.pools.bind fun g =>
    g.rows.map fun r => (g,r,once j a.ledger g r)

theorem offers_iff (i : Input) (a : Row) (g : Several.Pool) (r : Several.Entry) (m : Nat) :
    (g,r,m) ∈ offers i a ↔
      g ∈ (version i a.sheet).file.inventory.pools ∧ r ∈ g.rows ∧
      ∀ z, z ≤ m ↔ AllowedOnce (version i a.sheet) a.ledger g r z := by
  simp only [offers,Joint.collect,List.mem_map,Prod.mk.injEq,←once_iff]
  constructor
  · rintro ⟨_,u,_,w,rfl,rfl,rfl⟩
    exact ⟨u,w,fun _ => Iff.rfl⟩
  · rintro ⟨u,w,k⟩
    exact ⟨g,u,r,w,rfl,rfl,Nat.le_antisymm ((k _).mpr (Nat.le_refl _))
      ((k _).mp (Nat.le_refl _))⟩




theorem allBlocked_iff (p : Effect) (i : Input) :
    (∀ v z, possible p v i z=some true ↔ z=0) ↔
    Complete i ∧ (∃ q, EvidenceBook.Fits (book i) q) ∧
      ∀ q n s, Branch p i q n s →
        Plan (version i q) s (min n (Register.room s (version i q).file.main)) := by
  have byRow (v z) : possible p v i z=some true ↔ Complete i ∧
      ∃ q n s, Branch p i q n s ∧ (report v (version i q) n s).limits.allows z=true := by
    rw [possible_iff]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨q,n,s,x,b,h,e⟩
      exact ⟨q,n,s,b,(limits_iff v b z).mpr ⟨x,h,e⟩⟩
    · rintro ⟨q,n,s,b,h⟩
      obtain ⟨x,k,t⟩ := (limits_iff v b z).mp h
      exact ⟨q,n,s,x,b,k,t⟩
  simp only [byRow]
  constructor
  · intro all
    obtain ⟨c,q,_,_,b,_⟩ := (all .uncovered 0).mpr rfl
    obtain ⟨_,f,_⟩ := b.original
    refine ⟨c,⟨q,f⟩,?_⟩
    intro a n s k
    apply (blocked_iff k).mp
    intro v z
    have zero (y) (allowed : (report v (version i a) n s).limits.allows y=true) : y=0 :=
      (all v y).mp ⟨c,a,n,s,k,allowed⟩
    refine ⟨zero z,?_⟩
    rintro rfl
    have someLimit := (limits_iff v k _).mpr
      ⟨_,(live _ _ _ 0 k.bounds.1 k.bounds.2).1,rfl⟩
    rw [zero _ someLimit] at someLimit
    exact someLimit
  · rintro ⟨c,⟨q,m⟩,every⟩ v z
    constructor
    · rintro ⟨_,a,n,s,k,h⟩
      exact ((blocked_iff k).mpr (every a n s k) v z).mp h
    · rintro rfl
      obtain ⟨old,s,h⟩ := c.2.2 q m
      let n := AnswerTurn.gate p (packet i)
      have b : Branch p i q n s :=
        ⟨c.1,(AnswerTurn.extent_iff _ _ _ c.1.1).mp rfl,c.2.1,old,m,h⟩
      exact ⟨c,q,n,s,b,((blocked_iff b).mpr (every q n s b) v 0).mpr rfl⟩

end Dogma.Secondary.AnswerSeries

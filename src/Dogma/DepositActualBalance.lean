import Dogma.DepositActual

set_option autoImplicit false
namespace Dogma.Deposit.Actual
open Price


def Explains (c : Case) (xs : Tape) (t : Moment) : State → Prop
  | .lodged z => Facts c xs t ∧ Outcome c.finish (part xs t) z
  | .paid => match c with
    | .price r p => known r t = true ∧ seen p t = none ∧ part xs t = [] ∧
        directEnd r.original.atPlace.claim r.original.payment t r.original.accepted = true
    | .paper .. => False
  | .outstanding => match c with
    | .price r p => known r t = true ∧ seen p t = none ∧ part xs t = [] ∧
        r.original.accepted = false
    | .paper .. => False

theorem book_iff (c xs t s) : book c xs t = some s ↔ Explains c xs t s := by
  cases s with
  | lodged z => exact lodged_iff ..
  | paid =>
    cases c with
    | price _ _ => exact direct_iff ..
    | paper _ _ _ => simp [book,Explains,Defects.if_result,Option.map_eq_some]
  | outstanding =>
    cases c with
    | price _ _ => exact refused_iff ..
    | paper _ _ _ => simp [book,Explains,Defects.if_result,Option.map_eq_some]

def left (c : Case) (xs : Tape) (t : Moment) :=
  (book c xs t).map fun s => c.debt.units - credited c.debt s

def stock (c : Case) (xs : Tape) (t : Moment) :=
  (book c xs t).map fun s => if s = .lodged .held then c.debt.units else 0

theorem credit (b : Bond) (s : State) :
    credited b s ≤ b.units ∧ b.units - credited b s =
      if s = .outstanding ∨ s = .lodged (.out .buyer) then b.units else 0 := by
  cases s with
  | lodged p =>
    cases p with
    | held => simp [credited,Phase.restored]
    | out k => cases k <;> simp [credited,Phase.restored]
  | _ => simp [credited]

theorem balances (c xs t s n m) :
    (book c xs t = some s ∧ left c xs t = some n ∧ stock c xs t = some m) ↔
    Explains c xs t s ∧
      n = (if s = .outstanding ∨ s = .lodged (.out .buyer) then c.debt.units else 0) ∧
      m = (if s = .lodged .held then c.debt.units else 0) := by
  rw [← book_iff]
  apply and_congr_right
  intro h
  simp [left,stock,h,(credit ..).2]
  exact and_congr eq_comm eq_comm

theorem left_iff (c xs t n) : left c xs t = some n ↔ ∃ s, Explains c xs t s ∧
    n = (if s = .outstanding ∨ s = .lodged (.out .buyer) then c.debt.units else 0) := by
  simp [left,Option.map_eq_some,book_iff,(credit ..).2]
  exact exists_congr fun _ => and_congr_right' eq_comm



theorem cashBalance (r d xs t z n) :
    (book (.price r (some d)) xs t = some (.lodged z) ∧
      left (.price r (some d)) xs t = some n) ↔
    Ending.audit r d xs t = some z ∧
      r.original.atPlace.claim.units - settled (file r d) z = n := by
  rw [← cash_iff]
  apply and_congr_right
  intro h
  rw [left,h]
  exact Option.some.injEq _ _ |>.to_iff



theorem exhausted (c xs t k) (h : book c xs t = some (.lodged (.out k))) :
    stock c xs t = some 0 ∧ left c xs t = some (if k = .buyer then c.debt.units else 0) := by
  cases k <;> simp [stock,left,h,credited,Phase.restored]


theorem report_iff (f ys z) (no : compulsory f = false) :
    Report f ys z ↔ Outcome none ys z := by
  cases z with
  | held => rfl
  | out k =>
    unfold Report Outcome Transfer
    apply exists_congr
    intro e
    apply and_congr_right
    intro _
    apply and_congr_right
    rintro ⟨o,n,m⟩
    cases k with
    | buyer => simp [Deposit.request_iff f ys e o n m,Applied,prior,List.mem_filter,and_assoc]
    | seller =>
      simp [authorizes,m,after_clear f _ no,Applied,EndBefore,has_iff,prior,List.mem_filter,and_assoc]

theorem old_lodged (r p xs t z) : Price.hear r p xs t = some (.lodged z) ↔
    Facts (.price r p) xs t ∧ Outcome none (part xs t) z := by
  have no (d : Contribution) := (no_pact (file r d) rfl).1
  rw [Price.depositedAt]
  constructor
  · rintro ⟨a,d,b,u,ids,same,g,j,rep⟩
    have self : seen (some d) t = some d := congrArg (fun v => seen v t)
      (entry_of_seen _ _ _ b).symm |>.trans b
    exact ⟨⟨d,b,a,self,u,ids,same,g,j⟩,(report_iff _ _ _ (no d)).mp rep⟩
  · rintro ⟨⟨d,b,a,_,u,ids,same,g,j⟩,rep⟩
    exact ⟨a,d,b,u,ids,same,g,j,(report_iff _ _ _ (no d)).mpr rep⟩

def Logged (ys : Tape) := ∃ a ∈ ys, a.what.move = .clear

theorem from_log (v ys z) (a : Aligned v ys) : Outcome none ys z ↔
    Outcome v ys z ∧ (z = .out .seller → Logged ys) := by
  cases z with
  | held => simp [Outcome]
  | out k =>
    cases k with
    | buyer => simp [Outcome,Transfer]
    | seller =>
      simp [Outcome,Transfer,EndBefore]
      constructor
      · rintro ⟨e,p,m,⟨b,h,u,g⟩,ask⟩
        exact ⟨⟨e,p,m,.inr ⟨b,h,u,g⟩,ask⟩,b,h,g⟩
      · rintro ⟨⟨e,p,m,early,ask⟩,b,h,g⟩
        refine ⟨e,p,m,?_,ask⟩
        rcases early with ⟨w,i,j⟩|ok
        · exact ⟨b,h,(a.1 b h g w i) ▸ j,g⟩
        · exact ok



theorem legacy_iff (r p xs t s) :
    Price.hear r p xs t = some s ↔ book (.price r p) xs t = some s ∧
      (s = .lodged (.out .seller) → Logged (part xs t)) := by
  cases s with
  | paid => simp [Price.ordinary,direct_iff]
  | outstanding => simp [Price.refused,refused_iff]
  | lodged z =>
    rw [old_lodged,lodged_iff,and_assoc]
    apply and_congr_right
    intro f
    simpa using from_log _ _ z (agreement _ _ _ f)

theorem preserved (r p xs t) (h : Price.hear r p xs t ≠ none) :
    book (.price r p) xs t = Price.hear r p xs t ∧
    left (.price r p) xs t = Price.left r p xs t := by
  cases w : Price.hear r p xs t with
  | none => contradiction
  | some s =>
    have e := ((legacy_iff ..).mp w).1
    exact ⟨e,by rw [left,Price.left,w,e]; rfl⟩

theorem missing (c xs t) (paid : book c xs t = some (.lodged (.out .seller)))
    (n : ¬ Logged (part xs t)) :
    ∃ u e, c.finish = some u ∧ payments (part xs t) = [e] ∧ u.earlier e.time = true := by
  obtain ⟨_,e,m,_,q,_⟩ := (lodged_iff ..).mp paid
  rcases q with j|⟨u,h,i⟩|⟨a,b,_,g⟩
  · cases j
  · exact ⟨u,e,h,m,i⟩
  · exact False.elim (n ⟨a,b,g⟩)

theorem difference (r p xs t) :
    left (.price r p) xs t ≠ Price.left r p xs t ↔
    book (.price r p) xs t = some (.lodged (.out .seller)) ∧ ¬Logged (part xs t) := by
  constructor
  · intro diff
    have no : Price.hear r p xs t = none := by
      cases a : Price.hear r p xs t with
      | none => rfl
      | some s => exact False.elim (diff (preserved _ _ _ _ (by simp [a])).2)
    cases b : book (.price r p) xs t with
    | none => simp [left,Price.left,no,b] at diff
    | some s =>
      have impossible (z : s = .lodged (.out .seller) → Logged (part xs t)) : False := by
        have h := (legacy_iff ..).mpr ⟨b,z⟩
        rw [no] at h
        cases h
      by_cases h : s = .lodged (.out .seller)
      · exact ⟨by rw [h],fun a => impossible (fun _ => a)⟩
      · exact False.elim (impossible (fun a => False.elim (h a)))
  · rintro ⟨b,n⟩
    cases a : Price.hear r p xs t with
    | none => simp [left,Price.left,a,b]
    | some s =>
      obtain ⟨j,k⟩ := (legacy_iff ..).mp a
      exact False.elim (n (k (Option.some.inj (j.symm.trans b))))

theorem agree (r p xs t) (h : r.ends = none ∨ Logged (part xs t)) :
    left (.price r p) xs t = Price.left r p xs t := by
  apply Decidable.byContradiction
  intro bad
  obtain ⟨paid,n⟩ := (difference ..).mp bad
  obtain ⟨u,e,w,_⟩ := missing _ _ _ paid n
  change r.ends = some u at w
  rw [h.resolve_right n] at w
  cases w

theorem uniqueDate (c xs t u) (f : Facts c xs t) (date : c.finish = some u) (e : Step) :
    EndBefore c.finish (part xs t) e ↔ u.earlier e.time = true := by
  constructor
  · rintro (⟨w,i,j⟩|⟨a,m,i,g⟩)
    · rw [date] at i
      cases i
      exact j
    · rw [(agreement _ _ _ f).1 a m g u date]
      exact i
  · exact fun j => .inl ⟨u,date,j⟩

theorem issuedAt (c xs t u) (date : c.finish = some u) :
    book c xs t = some (.lodged (.out .seller)) ↔
    Facts c xs t ∧ ∃ e, payments (part xs t) = [e] ∧
      (∃ o n, e.what.move = .paid .seller o n) ∧ u.earlier e.time = true ∧
      Applied (prior (part xs t) e) .seller := by
  rw [lodged_iff]
  apply and_congr_right
  intro f
  simp [Outcome,Transfer,uniqueDate _ _ _ _ f date]

theorem onRequest (c xs t) :
    book c xs t = some (.lodged (.out .buyer)) ↔
    Facts c xs t ∧ ∃ e, payments (part xs t) = [e] ∧
      (∃ o n, e.what.move = .paid .buyer o n) ∧ Applied (prior (part xs t) e) .buyer := by
  simp [lodged_iff,Outcome,Transfer]


theorem nonempty (c xs t s) (h : book c xs t = some s) (n : part xs t ≠ []) :
    ∃ z, s = .lodged z ∧ Facts c xs t ∧ Outcome c.finish (part xs t) z := by
  have g := (book_iff ..).mp h
  cases s with
  | lodged z => exact ⟨z,rfl,g⟩
  | _ => cases c <;> simp [Explains,n] at g

theorem conflict (c xs t u e) (date : c.finish = some u) (m : e ∈ part xs t)
    (g : e.what.move = .clear) (bad : u ≠ e.time) : book c xs t = none := by
  cases b : book c xs t with
  | none => rfl
  | some s =>
    obtain ⟨_,_,h,_⟩ := nonempty _ _ _ _ b (by intro p; rw [p] at m; cases m)
    exact False.elim (bad ((agreement _ _ _ h).1 e m g u date))

theorem twoPayments (c xs t a b rest) (h : payments (part xs t) = a :: b :: rest) :
    book c xs t = none := by
  cases w : book c xs t with
  | none => rfl
  | some s =>
    obtain ⟨z,_,_,g⟩ := nonempty _ _ _ _ w (by intro p; rw [p] at h; cases h)
    cases z <;> simp [Outcome,h] at g



theorem finalPayee (c xs t u k s) (h : book c xs t = some (.lodged (.out k)))
    (later : t.through u = true) (ok : book c xs u = some s) : s = .lodged (.out k) := by
  obtain ⟨_,e,one,⟨o,n,pay⟩,_⟩ := (lodged_iff ..).mp h
  have mem : e ∈ payments (part xs t) := by simp [one]
  obtain ⟨inPart,tag⟩ := List.mem_filter.mp mem
  obtain ⟨m,early⟩ := (part_iff ..).mp inPart
  have visible : e.time.through u = true := by
    simp only [Moment.through_iff] at later early ⊢
    omega
  have cur := (part_iff ..).mpr ⟨m,visible⟩
  have hit : e ∈ payments (part xs u) := List.mem_filter.mpr ⟨cur,tag⟩
  obtain ⟨z,rfl,_,out⟩ := nonempty _ _ _ _ ok (by intro p; rw [p] at cur; cases cur)
  cases z with
  | held => simp [show payments (part xs u) = [] from out] at hit
  | out j =>
    obtain ⟨b,uniq,⟨_,_,p⟩,_⟩ := out
    simp [uniq] at hit
    subst b
    rw [pay] at p
    cases p
    rfl



def withoutClear (xs : Tape) := xs.filter (fun a => a.what.move != .clear)

theorem omit_mem (xs a) : a ∈ withoutClear xs ↔ a ∈ xs ∧ a.what.move ≠ .clear := by
  simp [withoutClear,List.mem_filter]

theorem omit_part (xs t) : part (withoutClear xs) t = withoutClear (part xs t) := by
  unfold part withoutClear
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases c : a.what.move != .clear <;> cases b : a.time.through t <;>
      simp [List.filter,c,b,ih]

theorem omit_payments (xs) : payments (withoutClear xs) = payments xs := by
  unfold payments withoutClear
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases c : a.what.move = .clear
    · simp [List.filter,c,show withdrawal .clear = false from rfl,ih]
    · simp [List.filter,(bne_iff_ne ..).mpr c,ih]

theorem omit_applied (xs e k) :
    Applied (prior (withoutClear xs) e) k ↔ Applied (prior xs e) k := by
  simp only [Applied,prior,List.mem_filter,omit_mem]
  apply exists_congr
  intro a
  by_cases g : a.what.move = .clear
  · cases k <;> simp [g]
  · simp [g]

theorem omit_valid (f d xs) (v : Valid f d xs) : Valid f d (withoutClear xs) := by
  refine ⟨Trace.ordered_subset v.1 _,?_⟩
  intro a m
  obtain ⟨u,i,j,b,t,g,z⟩ := v.2 a ((omit_mem ..).mp m).1
  refine ⟨u,i,j,b,t,g,?_⟩
  cases w : a.what.move <;> simp only [w] at z <;> try exact z
  obtain ⟨x,y,s,key,l⟩ := z
  exact ⟨x,(omit_mem ..).mpr ⟨y,by simp [l]⟩,s,key,l⟩

theorem omit_facts (c xs t) (h : Facts c xs t) : Facts c (withoutClear xs) t := by
  have vacuous (v : Option Moment) : Aligned v (part (withoutClear xs) t) := by
    rw [omit_part]
    exact ⟨fun a m k => False.elim (((omit_mem ..).mp m).2 k),
      fun a m _ _ k => False.elim (((omit_mem ..).mp m).2 k)⟩
  cases c with
  | price r p =>
    obtain ⟨d,seenP,knownR,seenD,g,ids,_,ok,v⟩ := h
    refine ⟨d,seenP,knownR,seenD,g,?_,(sameEnd_iff ..).mpr (vacuous _),ok,?_⟩
    · rw [omit_part]
      exact fun e m => ids e ((omit_mem ..).mp m).1
    · rw [omit_part]
      exact omit_valid _ _ _ v
  | paper f d u =>
    obtain ⟨i,j,k,_,ok,v⟩ := h
    exact ⟨i,j,k,vacuous _,ok,by rw [omit_part]; exact omit_valid _ _ _ v⟩



theorem omit_book (c xs t u) (h : Facts c xs t) (date : c.finish = some u) :
    book c (withoutClear xs) t = book c xs t := by
  have g := omit_facts _ _ _ h
  apply Option.ext
  intro s
  change book c (withoutClear xs) t = some s ↔ book c xs t = some s
  cases s with
  | lodged z =>
    rw [lodged_iff,lodged_iff,and_iff_right g,and_iff_right h]
    cases z with
    | held => simp [Outcome,omit_part,omit_payments]
    | out k =>
      simp only [Outcome,Transfer,uniqueDate _ _ _ _ g date,uniqueDate _ _ _ _ h date]
      simp only [omit_part,omit_payments,omit_applied]
  | _ =>
    cases c with
    | price r p =>
      obtain ⟨d,b,_⟩ := h
      simp [direct_iff,refused_iff,b]
    | paper f d v => simp [book_iff,Explains]

theorem paperAgreement (f d xs t z) (g : Facts (.paper f d none) xs t) :
    book (.paper f d none) xs t = some (.lodged z) ↔ check f d xs t = some z := by
  rw [lodged_iff,check_iff, and_iff_right g]
  have valid := g.2.2.2.2
  rw [Accounted,and_iff_right valid.1,and_iff_right valid.2]
  exact (report_iff _ _ _ (no_pact f g.2.1).1).symm

end Dogma.Deposit.Actual

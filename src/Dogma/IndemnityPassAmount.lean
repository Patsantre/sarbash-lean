import Dogma.IndemnityPassTitle



set_option autoImplicit false
namespace Dogma.Indemnify.Title.Pass

theorem includesLast (r : Bond) (t : Moment) (es : Payments) (e : Item Delivery)
    (cut : e.time.through t = true) (pay : Qualifies r e) :
    e.what.units ≤ volume r t (es ++ [e]) := by
  induction es with
  | nil => simp [volume,cut,(direct_iff ..).mpr pay]
  | cons y ys ih =>
    rw [List.cons_append,volume]
    exact Nat.le_trans ih (Nat.le_add_left ..)



theorem proportional (c d es e b z)
    (h : run c d .proportional es e = some (b,some z)) :
    let f := c.file
    let s := previous c .proportional b.agreed es
    z.acquired.b.units =
      min s.retained (min (min (f.damage.gross - s.recovery) (b.agreed - s.covered)) e.what.units) ∧
    0 < z.acquired.b.units ∧ z.acquired.b.units ≤ b.cover.credited ∧
    z.acquired.b.units ≤ f.original.b.units := by
  intro f s
  obtain ⟨l,_,t,pay,rem,pos,x⟩ := (run_iff ..).mp h
  have mem : e ∈ es ++ [e] := List.mem_append_of_mem_right _ (List.mem_cons_self ..)
  have a := (direct_iff ..).mpr pay
  have side : addressee f f.damage.gross e = .coverage := (route ..).mpr
    ⟨l.2.1.2 e mem ((direct_iff ..).mp a),(direct_iff ..).mp a⟩
  have eq : z.acquired.b.units =
      min s.retained (credit (Partial.limit f b.agreed s e) s e) := by
    rw [x.2.1]; rfl
  have nonzero : 0 < z.acquired.b.units := by
    rw [eq]
    exact Nat.lt_min.mpr ⟨rem,pos⟩
  rw [Partial.amountPaid _ _ _ _ side] at eq
  have maxRight : s.account = f.original.b.units :=
    (Partial.throughList f .proportional b.agreed (start f) (seen c.window es)
      (Nat.zero_le _) (Nat.zero_le _)).1
  have allPaid : e.what.units ≤ b.received := by
    rw [← (received_iff ..).mpr l.2.2.1]
    exact includesLast _ _ _ _ t pay
  have bound := l.2.2.2.2
  rw [← (settle_iff ..).mpr bound]
  simp only [State.account] at maxRight
  simp only [settle]
  change _ ∧ _ ∧ z.acquired.b.units ≤ min (min b.agreed f.damage.gross) b.received ∧ _
  exact ⟨eq,nonzero,by omega,by omega⟩



def portion (p : Extent) (loss agreed paid right : Nat) :=
  let cap := min loss agreed
  match p with
  | .proportional => min right (min cap paid)
  | .whole => if 0 < min cap paid then right else 0
  | .afterFull | .lastProvider => if 0 < cap ∧ cap ≤ paid then right else 0

theorem firstAmount (f : File) (p n e)
    (k : addressee f f.damage.gross e = .coverage) :
    min (start f).retained (request p (Partial.limit f n (start f) e) (start f) e) =
      portion p f.damage.gross n e.what.units f.original.b.units := by
  cases p <;> simp only [Partial.limit,k,Partial.ceiling,if_true,portion,request,
    credit,start,State.recovery,Nat.add_zero,Nat.zero_add,Nat.sub_zero]
  all_goals (repeat' split) <;> omega

def change (f : File) (e : Item Delivery) : Cession.Move :=
  ⟨e.uid,f.original.b.deal,f.original.b.key,f.original.b.debtor,
   f.original.b.creditor,provider f,e.time⟩



theorem single_iff (c d p e n z) :
    run c d p [] e = some (post c.file.damage.gross n e.what.units, some z) ↔
    Due c n ∧ Foundation c d [e] ∧ e.time.through c.window.cut = true ∧
    c.file.damage.since.through e.time = true ∧ Qualifies (obligation c.file.terms n) e ∧
    let m := portion p c.file.damage.gross n e.what.units c.file.original.b.units
    0 < m ∧ Cession.Split c.file.original (change c.file e) m z := by
  rw [run_iff]
  change (Ledger c [e] (post c.file.damage.gross n e.what.units) ∧
    Foundation c d [e] ∧ e.time.through c.window.cut = true ∧
    Qualifies (obligation c.file.terms n) e ∧
    let s := start c.file
    let m := request p (Partial.limit c.file n s e) s e
    0 < s.retained ∧ 0 < m ∧ Cession.Split c.file.original (change c.file e) (min s.retained m) z) ↔ _
  constructor
  · rintro ⟨l,k,t,a,r,q,x⟩
    have pay := (direct_iff ..).mpr a
    have u := l.2.1.2 e (List.mem_cons_self ..) ((direct_iff ..).mp pay)
    refine ⟨l.1,k,t,u,a,?_⟩
    dsimp only
    rw [← firstAmount c.file p n e ((route ..).mpr
      ⟨u,(direct_iff ..).mp pay⟩)]
    exact ⟨Nat.lt_min.mpr ⟨r,q⟩,x⟩
  rintro ⟨due,k,t,u,a,pos,x⟩
  have pay := (direct_iff ..).mpr a
  have l : books c [e] = some (post c.file.damage.gross n e.what.units) := by
    have ok : inTime c [e] = true := by simp [inTime,Trace.ordered,u]
    simp [books,(duty_iff ..).mpr due,ok,volume,pay,t]
  rw [← firstAmount c.file p n e ((route ..).mpr ⟨u,(direct_iff ..).mp pay⟩)] at pos x
  exact ⟨(books_iff ..).mp l,k,t,a,(Nat.lt_min.mp pos).1,(Nat.lt_min.mp pos).2,x⟩



theorem irrelevant (c : Case) (r : Option Ballots.Record)
    (h : voting c.file.terms.risk = false) (d p es e) :
    let other := {c with file := {c.file with ballot := r}}
    duty other = duty c ∧ books other (es ++ [e]) = books c (es ++ [e]) ∧
    run other d p es e = run c d p es e := by
  intro other
  have a : duty other = duty c := by
    simp only [duty,paper,other,h,Bool.false_eq_true,if_false]
    rfl
  have b : books other (es ++ [e]) = books c (es ++ [e]) := by
    rw [books,books,a]; rfl
  refine ⟨a,b,?_⟩
  rw [run,run,b]
  rfl

theorem sameBasis (w a i x) (rest : x.restored = 0) :
    Indemnify.amount w a i [x] .occurrence = Indemnify.amount w a i [x] .afterReturns := by
  have v : ∀ b k, total b (documented w (relevant w a i [x])) =
      total k (documented w (relevant w a i [x])) := by
    intro b k
    simp only [documented,relevant,List.filter_cons,List.filter_nil]
    split
    · simp only [List.filter_cons,List.filter_nil]
      split
      · cases b <;> cases k <;> simp [total,unit,rest]
      rfl
    rfl
  simp only [Indemnify.amount]
  rw [v (method a .occurrence) (method a .afterReturns)]



theorem originalGross (c d xs n) (v : c.reading = .both) (l : c.location = .included)
    (h : Due c n) (k : Foundation c d xs) :
    gross c.file c.window = some n := by
  obtain ⟨pos,o,w,dl,b,_,_,_,amt⟩ := h
  rw [v,l] at o
  have normal := (positive _ _ _ _ _ _ _ _ pos).mpr ⟨o,amt⟩
  unfold gross
  simp only [k.1,Bool.not_true,Bool.false_eq_true,if_false]
  cases r : c.file.terms.risk with
  | vote who expected =>
    have debtor := k.2.1.2.1.symm.trans (k.2.2.1 who expected r)
    simp only [if_pos debtor]
    obtain ⟨slip,same,id,opp⟩ := b (by rw [r]; rfl)
    have neq : slip.choice.vote ≠ expected := by
      simp only [upset,r,Bool.and_eq_true,bne_iff_ne] at opp
      exact opp.2
    have rest : c.file.damage.restored = 0 := by
      simp only [directLoss,Bool.and_eq_true,beq_iff_eq] at dl
      exact dl.1.2
    exact (Ballots.vote_iff _ _ _ _ _ _ _ _ r pos).mpr
      ⟨slip,same,id,o,w,neq,(sameBasis _ _ _ _ rest).trans amt⟩
  | _ => exact normal



theorem compatible (c d p es e b) (v : c.reading = .both) (l : c.location = .included)
    (h : books c (es ++ [e]) = some b) (k : Foundation c d (es ++ [e]))
    (width : b.agreed ≤ c.file.damage.gross) :
    transfer c d p es e = Partial.last c.file d.act p c.window es e := by
  have ledger := (books_iff ..).mp h
  have g := originalGross _ _ _ _ v l ledger.1 k
  have a := (linked_iff _ _ _ _ ledger).mpr k
  have ok : Partial.admitted c.file d.act c.window (es ++ [e]) b.agreed = true := by
    have j := a
    simp only [linked,Bool.and_eq_true,Nat.min_eq_left width] at j
    exact j.1.1.1.2
  cases t : e.time.through c.window.cut <;>
    simp [transfer,run,h,a,Partial.last,Partial.run,g,ok,t,previous]




def onSite (c : Case) (r : Site.Book.Record) (k : Site.Contract) (p : Extent)
    (es : Payments) (e : Item Delivery) :=
  if Site.Book.accepts r k && Site.valid c.file k c.window (es ++ [e]) then
    transfer c ⟨k.record,k.born⟩ p es e
  else none

theorem onSite_iff (c r k p es e z) : onSite c r k p es e = some z ↔
    r.verified = .yes ∧ r.principal = k.main ∧ r.subordinate = k.sub ∧
    0 < k.main.units ∧ 0 < k.sub.units ∧
    Site.valid c.file k c.window (es ++ [e]) = true ∧
    ∃ b, Passage c ⟨k.record,k.born⟩ p es e b z := by
  simp [onSite,Defects.if_result,Site.Book.accepts,transfer_iff,and_assoc]




theorem posted (c d p es e b z) (h : run c d p es e = some (b,some z)) :
    let f := c.file
    let s := previous c p b.agreed es
    let u := previous c p b.agreed (es ++ [e])
    u.covered = s.covered +
      min (min (f.damage.gross - s.recovery) (b.agreed - s.covered)) e.what.units ∧
    s.covered < u.covered ∧
    u.retained = z.prior.b.units ∧ u.moved = s.moved + z.acquired.b.units ∧
    u.account = f.original.b.units ∧ u.recovery ≤ f.damage.gross ∧ u.covered ≤ b.agreed := by
  intro f s u
  obtain ⟨l,k,t,pay,r,q,x⟩ := (run_iff ..).mp h
  have mem : e ∈ es ++ [e] := List.mem_append_of_mem_right _ (List.mem_cons_self ..)
  have a := (direct_iff ..).mpr pay
  have day := l.2.1.2 e mem ((direct_iff ..).mp a)
  have side : addressee f f.damage.gross e = .coverage := (route ..).mpr
    ⟨day,(direct_iff ..).mp a⟩
  let n := Partial.limit f b.agreed s e
  have sl := k.2.2.2.1
  simp only [evidence,Bool.and_eq_true,and_assoc] at sl
  have ok : assign f p n s e = some z :=
    (passes ..).mpr ⟨k.1,k.2.1.2.2.2.2.2.2,sl.1,(direct_iff ..).mp a,day,r,q,x⟩
  have pos : 0 < credit n s e := by
    change 0 < request p n s e at q
    cases p <;> simp only [request] at q
    all_goals first | exact q | (split at q <;> omega)
  have tail : ∀ ys, seen c.window (ys ++ [e]) = seen c.window ys ++ [e] := by
    intro xs
    unfold seen
    induction xs with
    | nil => simp [t]
    | cons y ys ih => cases j : y.time.through c.window.cut <;> simp [List.filter_cons,j,ih]
  have applied : u = step f p n s e := by
    dsimp only [u,previous,Partial.walk]
    rw [tail,List.foldl_append]; rfl
  have cap := Partial.amountPaid f b.agreed s e side
  have balance := Partial.throughList f p b.agreed (start f) (seen c.window (es ++ [e]))
    (Nat.zero_le _) (Nat.zero_le _)
  refine ⟨?_,?_,?_,?_,balance.1,balance.2.1,balance.2.2.1⟩
  all_goals rw [applied, step, show addressee f n e = .coverage from side]
  · exact congrArg (s.covered + ·) cap
  · exact Nat.lt_add_of_pos_right pos
  · have split := (keeps _ _ _ _ _ _ ok).1
    simp only [book,moved,ok,Option.map,Option.getD]
    omega
  · simp [book,moved,ok]

end Dogma.Indemnify.Title.Pass

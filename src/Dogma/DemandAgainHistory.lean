import Dogma.DemandAgain



set_option autoImplicit false
namespace Dogma.DemandAgain
open Secondary Secondary.Triangle Secondary.Triangle.Opposition
open Secondary.Correspondence.Settlement
open Writ Writ.Requests

def Fits (n : Nat) (xs : List Step) :=
  ∀ (pre : List Step) (e : Step) (post : List Step) (t : Title),
    xs=pre++e::post → e.what=.ask t → repaid pre+t.amount≤n

theorem fits_nil (n) : Fits n [] := by
  intro pre e post t eq
  cases pre <;> contradiction

theorem fits_cons {k e} (le : cents e≤k) (es : List Step) : Fits k (e::es) ↔
    (∀ t,e.what=.ask t → t.amount≤k) ∧ Fits (k-cents e) es := by
  constructor
  · intro f
    refine ⟨fun t h => by simpa [repaid] using f [] e es t rfl h,?_⟩
    intro pre a post t eq h
    have u := f (e::pre) a post t (by rw [eq];rfl) h
    rw [repaid] at u
    omega
  · rintro ⟨head,tail⟩ pre a post t eq h
    cases pre with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      simpa [repaid] using head t h
    | cons b bs =>
      obtain ⟨rfl,rest⟩ := List.cons.inj eq
      have u := tail bs a post t rest h
      rw [repaid]
      omega

theorem within_iff {n k} (le : k≤n) (p : Payment) (e : Step) :
    Requests.Within p n k e ↔ Attributed p n e ∧ cents e≤k ∧
      ∀ t,e.what=.ask t → t.amount≤k := by
  cases h : e.what with
  | ask t =>
    simp [Requests.Within,Attributed,cents,h,and_assoc]
    exact fun _ _ a => Nat.le_trans a le
  | pay t d => simp [Requests.Within,Attributed,cents,h,and_assoc]

theorem mark_old {s : Requests.File} {n k e} (law : Requests.Within s.p n k e) (b : Bool) :
    mark s e k b=⟨e,k,k-cents e,b,answerFor s e b⟩ := by
  have le : Requests.volume e≤k := (Bool.and_eq_true ..).mp
    ((Requests.within ..).mpr law) |>.2 |> of_decide_eq_true
  simp [mark,le]


theorem strict_scan {n k} (le : k≤n) (s xs a) :
    walk s n k xs=some a ↔ scan s n k xs=some a ∧ Fits k xs := by
  induction xs generalizing k a with
  | nil => simp [walk,scan,fits_nil]
  | cons e es ih =>
    rw [accounted,scan_cons]
    constructor
    · intro j
      cases j with
      | @add _ _ _ m b r law seen amt tail =>
        have eq : k-cents e=m := by omega
        subst m
        obtain ⟨id,cash,small⟩ := (within_iff le ..).mp law
        obtain ⟨g,f⟩ := (ih (k:=k-cents e) (by omega) r).mp ((accounted ..).mpr tail)
        refine ⟨⟨id,cash,b,seen,r,g,?_⟩,(fits_cons cash es).mpr ⟨small,f⟩⟩
        rw [mark_old law]
        rfl
    · rintro ⟨⟨id,cash,b,seen,r,g,rfl⟩,fit⟩
      obtain ⟨small,f⟩ := (fits_cons cash es).mp fit
      have law := (within_iff le ..).mpr ⟨id,cash,small⟩
      have tail := (accounted ..).mp ((ih (k:=k-cents e) (by omega) r).mpr ⟨g,f⟩)
      rw [mark_old law]
      exact .add law seen (Nat.add_sub_of_le cash) tail

theorem strict_ledger (s xs c z) : Requests.evaluate s xs c=some z ↔
    ledgerAt s xs c=some z ∧ Fits z.basis.amount (visible xs c) := by
  rw [Requests.history,ledger_iff,←accounted,strict_scan (Nat.le_refl _)]
  simp only [and_assoc]

theorem old_facts (s xs q k) : RequestFacts s xs q k ↔
    Facts s xs q k ∧ Fits (repaid (visible xs q.time)+k) (visible xs q.time) := by
  constructor
  · rintro ⟨v,t,o,⟨a,j,rfl⟩,id,pos,_,le⟩
    obtain ⟨g,f⟩ := (strict_scan (Nat.le_refl _) ..).mp ((accounted ..).mpr j)
    obtain ⟨past,sum⟩ := (scan_iff ..).mp ⟨_,g,rfl⟩
    exact ⟨⟨v,t,o,past,sum,id,pos,le⟩,sum.symm ▸ f⟩
  · rintro ⟨⟨v,t,o,past,sum,id,pos,le⟩,f⟩
    rw [sum] at f
    obtain ⟨a,g,h⟩ := (scan_iff ..).mpr ⟨past,sum⟩
    have j := (accounted ..).mp ((strict_scan (Nat.le_refl _) ..).mpr ⟨g,f⟩)
    exact ⟨v,t,o,⟨a,j,h⟩,id,pos,by omega,le⟩



theorem old_iff (s xs q k e) : Requests.reply s xs q=some (k,e) ↔
    replyAgain s xs q=some (k,e) ∧ Fits (repaid (visible xs q.time)+k) (visible xs q.time) := by
  rw [Requests.decision,old_facts,decision_iff]
  exact ⟨fun ⟨⟨p,f⟩,d⟩ => ⟨⟨p,d⟩,f⟩,fun ⟨⟨p,d⟩,f⟩ => ⟨⟨p,f⟩,d⟩⟩

theorem only_change {s xs q k e} (ok : replyAgain s xs q=some (k,e)) :
    Requests.reply s xs q=none ↔
    ∃ (pre : List Step) (a : Step) (post : List Step) (t : Title),
      visible xs q.time=pre++a::post ∧ a.what=.ask t ∧
      repaid (visible xs q.time)+k<repaid pre+t.amount := by
  constructor
  · intro no
    apply Classical.byContradiction
    intro absent
    have hit := (old_iff ..).mpr ⟨ok,fun pre a post t eq h =>
      Nat.le_of_not_lt (fun lt => absent ⟨pre,a,post,t,eq,h,lt⟩)⟩
    rw [no] at hit
    contradiction
  · rintro ⟨pre,a,post,t,eq,h,lt⟩
    cases res : Requests.reply s xs q with
    | none => rfl
    | some pair =>
      obtain ⟨l,d⟩ := pair
      obtain ⟨other,f⟩ := (old_iff ..).mp res
      cases Option.some.inj (ok.symm.trans other)
      exact (Nat.not_lt_of_ge (f pre a post t eq h) lt).elim

theorem first (s q) : replyAgain s [] q=Requests.reply s [] q := by
  have fit (n) : Fits n (visible [] q.time) := by exact fits_nil _
  cases h : replyAgain s [] q with
  | some r => exact ((old_iff ..).mpr ⟨h,fit _⟩).symm
  | none =>
    cases old : Requests.reply s [] q with
    | none => rfl
    | some r => exact h.symm.trans ((old_iff ..).mp old).1

theorem initial {s : Requests.File} {q : Bill} (a : Stable s q.time) (top : s.share=.maximum) :
    replyAgain s [] q=oppose s.start s.clock s.mode s.horizon s.p s.es s.notices [] q
      s.complete s.objection := (first ..).trans (agreement a top)


theorem scanned {s n k xs a} (h : scan s n k xs=some a) :
    Past s n xs ∧ repaid xs+a.left=k ∧ a.rows.map Row.event=xs := by
  obtain ⟨p,sum⟩ := (scan_iff ..).mp ⟨_,h,rfl⟩
  refine ⟨p,sum,?_⟩
  clear p sum
  induction xs generalizing k a with
  | nil => cases Option.some.inj h; rfl
  | cons e es ih =>
    obtain ⟨_,_,_,_,r,g,rfl⟩ := (scan_cons ..).mp h
    exact congrArg (List.cons e) (ih g)



theorem split_scan {s n k xs ys a} (h : scan s n k (xs++ys)=some a) :
    ∃ front back, scan s n k xs=some front ∧ scan s n front.left ys=some back ∧
      a=combine front back := by
  induction xs generalizing k a with
  | nil => exact ⟨_,_,rfl,h,rfl⟩
  | cons e es ih =>
    obtain ⟨id,le,b,c,r,g,rfl⟩ := (scan_cons ..).mp h
    obtain ⟨u,v,f,t,rfl⟩ := ih g
    exact ⟨_,v,(scan_cons ..).mpr ⟨id,le,b,c,u,f,rfl⟩,t,rfl⟩

theorem keeps {s xs c d z w} (le : Moment.through c d=true)
    (left : ledgerAt s xs c=some z) (right : ledgerAt s xs d=some w) :
    z.basis=w.basis ∧ ∃ tail rows, visible xs d=visible xs c++tail ∧
      w.account.rows=z.account.rows++rows ∧ rows.map Row.event=tail ∧
      repaid tail+w.account.left=z.account.left := by
  obtain ⟨_,a,_,g⟩ := (ledger_iff ..).mp left
  obtain ⟨v,b,_,h⟩ := (ledger_iff ..).mp right
  have eq := fixed (s:=s) (c:=c) (d:=d) ((originates ..).mpr a) ((originates ..).mpr b)
  obtain ⟨ys,more⟩ := cutPrefix xs c d le v.2.2.1
  rw [←eq,more] at h
  obtain ⟨u,p,f,t,out⟩ := split_scan h
  have same := Option.some.inj (f.symm.trans g)
  subst u
  obtain ⟨_,cash,rows⟩ := scanned t
  exact ⟨eq,ys,p.rows,more,by rw [out];rfl,rows,by rw [out];exact cash⟩

theorem entry {s xs c z pre e post} (ok : ledgerAt s xs c=some z)
    (pos : visible xs c=pre++e::post) :
    ∃ k b, repaid pre+k=z.basis.amount ∧ Attributed s.p z.basis.amount e ∧
      cents e≤k ∧ Conditions s e.time b ∧ mark s e k b∈z.account.rows := by
  have h := ((ledger_iff ..).mp ok).2.2.2
  rw [pos] at h
  obtain ⟨u,v,f,g,out⟩ := split_scan h
  obtain ⟨id,le,b,d,r,_,rfl⟩ := (scan_cons ..).mp g
  refine ⟨u.left,b,(scanned f).2.1,id,le,d,?_⟩
  rw [out]
  exact List.mem_append_of_mem_right _ (List.mem_cons_self ..)



theorem ask_row {s xs c z pre e post t} (ok : ledgerAt s xs c=some z)
    (pos : visible xs c=pre++e::post) (ask : e.what=.ask t) :
    ∃ r∈z.account.rows, r.event=e ∧ repaid pre+r.before=z.basis.amount ∧ r.after=r.before ∧
      (r.met=false ↔ Breach s e.time) ∧
      (r.mayObject=none ↔ r.before<t.amount) ∧
      (r.mayObject=some .yes ↔ t.amount≤r.before ∧ Breach s e.time ∧ s.objection.heldThen=.yes) := by
  obtain ⟨k,b,sum,_,_,h,m⟩ := entry ok pos
  refine ⟨_,m,rfl,sum,?_,(breach_iff h).symm,?_⟩
  · simp [mark,cents,ask]
  · rw [breach_iff h]
    by_cases le : t.amount≤k <;> cases b <;>
      simp [mark,Requests.volume,answerFor,ask,power,le] <;> omega



theorem paid_row {s xs c z pre e post t d} (ok : ledgerAt s xs c=some z)
    (pos : visible xs c=pre++e::post) (pay : e.what=.pay t d) :
    t=z.basis ∧ d.giver=t.debtor ∧ d.recipient=t.creditor ∧
    d.forKey=s.p.actual.uid ∧ d.object=s.p.x.file.relation.debt.object ∧
    0<d.units ∧ repaid pre+d.units≤z.basis.amount ∧
    ∃ r∈z.account.rows, r.event=e ∧ d.units+r.after=r.before ∧ r.mayObject=none := by
  obtain ⟨k,b,sum,id,le,_,m⟩ := entry ok pos
  have o := ((ledger_iff ..).mp ok).2.1
  have base : z.basis=title s.p z.basis.amount := (bounds ((originates ..).mpr o)).1
  simp only [Attributed,pay,cents] at id le
  obtain ⟨eq,g,u,key,obj,p⟩ := id
  subst t
  refine ⟨base.symm,g,u,key,obj,p,by omega,_,m,rfl,?_,?_⟩
  · simp only [mark,cents,pay]; omega
  · simp [mark,answerFor,pay]

theorem no_double {s xs c z pre suffix} (ok : ledgerAt s xs c=some z)
    (pos : visible xs c=pre++suffix) (full : repaid pre=z.basis.amount) :
    z.account.left=0 ∧ ∀ e∈suffix, ∀ t d,e.what≠.pay t d := by
  have h := ((ledger_iff ..).mp ok).2.2.2
  rw [pos] at h
  obtain ⟨p,sum,_⟩ := scanned h
  rw [repaid_append] at sum
  refine ⟨by omega,?_⟩
  have zero : repaid suffix=0 := by omega
  have bound {a : Step} {ys : List Step} (m : a∈ys) : cents a ≤ repaid ys := by
    induction ys with
    | nil => cases m
    | cons e es ih =>
      rw [repaid]
      rcases List.mem_cons.mp m with rfl | t
      · omega
      · have := ih t; omega
  intro e m t d pay
  have id := (p e (List.mem_append_of_mem_right _ m)).1
  have small := bound m
  simp only [Attributed,cents,pay] at id small
  exact (Nat.not_lt_of_ge (Nat.le_trans small (Nat.le_of_eq zero))) id.2.2.2.2.2

theorem visible_append (xs ys : List Step) (c : Moment) :
    visible (xs++ys) c=visible xs c++visible ys c := by
  unfold visible
  induction xs with
  | nil => rfl
  | cons e es ih => cases h : e.time.through c <;> simp [h,ih]

theorem future (s xs extra c) (later : ∀ e∈extra,Moment.earlier c e.time=true) :
    ledgerAt s (xs++extra) c=ledgerAt s xs c := by
  have empty : visible extra c=[] := by
    apply List.filter_eq_nil.mpr
    intro e m le
    have lt := later e m
    simp only [Moment.before_iff,Moment.through_iff] at lt le
    omega
  simp only [ledgerAt,visible_append,empty,List.append_nil]


def amount (p : Payment) (b : Bill) (n : Nat) : Step :=
  asking {b with what:=title p n}

theorem valid_amount (s : Requests.File) (c : Moment) (pre post : List Step) (b : Bill) (m n : Nat) :
    Valid s c (pre++amount s.p b m::post) ↔ Valid s c (pre++amount s.p b n::post) := by
  have ordered : Trace.ordered (pre++amount s.p b m::post)=
      Trace.ordered (pre++amount s.p b n::post) := by
    induction pre with
    | nil => rfl
    | cons e es ih =>
      let sep := fun a : Step => e.uid != a.uid && e.time.earlier a.time
      change ((es++amount s.p b m::post).all sep && Trace.ordered (es++amount s.p b m::post)) =
        ((es++amount s.p b n::post).all sep && Trace.ordered (es++amount s.p b n::post))
      rw [ih]
      apply congrArg (fun x => x && Trace.ordered (es++amount s.p b n::post))
      apply Bool.eq_iff_iff.mpr
      simp [List.all_eq_true,Joint.append,or_imp,forall_and,sep,amount,asking]
  simp [Valid,←Trace.ordered_iff,ordered,Joint.append,or_imp,forall_and]
  intros; exact Iff.rfl

theorem facts_amount (s : Requests.File) (pre post : List Step) (b q : Bill)
    {m n : Nat} (hm : 0<m) (hn : 0<n) (k : Nat) :
    Facts s (pre++amount s.p b m::post) q k ↔ Facts s (pre++amount s.p b n::post) q k := by
  unfold Facts
  dsimp only
  rw [visible_append,visible_append]
  cases hit : b.time.through q.time with
  | false => simp [visible,amount,asking,hit]
  | true =>
    have step (i) : visible (amount s.p b i::post) q.time=amount s.p b i::visible post q.time := by
      simp [visible,amount,asking,hit]
    have push (a : Step) (es ys : List Step) : (a::es)++ys=a::(es++ys) := rfl
    simp only [step,List.append_assoc,push,valid_amount s q.time (visible pre q.time)
      (visible post q.time++[asking q]) b m n,repaid_append,repaid]
    simp [Past,Joint.append,or_imp,forall_and,amount,asking,Attributed,hm,hn,cents,title]



theorem amount_only (s : Requests.File) (pre post : List Step) (b q : Bill)
    {m n : Nat} (hm : 0<m) (hn : 0<n) :
    replyAgain s (pre++amount s.p b m::post) q=replyAgain s (pre++amount s.p b n::post) q := by
  have same (k e) : replyAgain s (pre++amount s.p b m::post) q=some (k,e) ↔
      replyAgain s (pre++amount s.p b n::post) q=some (k,e) := by
    rw [decision_iff,decision_iff,facts_amount s pre post b q hm hn]
  cases a : replyAgain s (pre++amount s.p b m::post) q with
  | some z => exact ((same ..).mp a).symm
  | none =>
    cases d : replyAgain s (pre++amount s.p b n::post) q with
    | none => rfl
    | some z => exact a.symm.trans ((same ..).mpr d)



theorem horizons {s xs q k e h l d}
    (one : replyAgain s xs q=some (k,e))
    (two : replyAgain {s with horizon:=h} xs q=some (l,d)) :
    k=l ∧ (e=d ↔ s.objection.heldThen=.no ∨
      (Breach s q.time ↔ Breach {s with horizon:=h} q.time)) := by
  obtain ⟨⟨_,t,a,_,m,_⟩,u,x,rfl⟩ := (decision_iff ..).mp one
  obtain ⟨⟨_,w,b,_,n,_⟩,v,y,rfl⟩ := (decision_iff ..).mp two
  have eq : t=w := Option.some.inj (((originates ..).mpr a).symm.trans ((originates ..).mpr b))
  subst w
  refine ⟨by omega,?_⟩
  rw [breach_iff x,breach_iff y]
  change power u s.objection.heldThen=power v s.objection.heldThen ↔ _
  cases u <;> cases v <;> simp [power,eq_comm]



theorem shared_receipt {s xs q k e sh l d a t money}
    (one : replyAgain s xs q=some (k,e))
    (two : replyAgain {s with share:=sh} xs q=some (l,d))
    (mem : a∈visible xs q.time) (pay : a.what=.pay t money) :
    root s q.time=some t ∧ root {s with share:=sh} q.time=some t ∧ k=l ∧ e=d := by
  obtain ⟨⟨_,u,o,p,m,_⟩,x,g,rfl⟩ := (decision_iff ..).mp one
  obtain ⟨⟨_,v,r,f,n,_⟩,y,j,rfl⟩ := (decision_iff ..).mp two
  have id := (p a mem).1
  have other := (f a mem).1
  simp only [Attributed,pay] at id other
  have hu : root s q.time=some u := (originates ..).mpr o
  have hv : root {s with share:=sh} q.time=some v := (originates ..).mpr r
  have same : t=u := id.1.trans (bounds hu).1.symm
  have same' : t=v := other.1.trans (bounds hv).1.symm
  have b : x=y := Option.some.inj (((tested ..).mpr g).symm.trans ((tested ..).mpr j))
  subst u
  subst v
  subst y
  exact ⟨hu,hv,by omega,rfl⟩



theorem notices {s : Requests.File} {a : Notice.File} (xs : List Step) (q : Bill)
    (same : Notice.seen a q.time=Notice.seen s.notices q.time) :
    replyAgain {s with notices:=a} xs q=replyAgain s xs q := by
  have check (u b) (le : Moment.through u q.time=true) :
      Conditions {s with notices:=a} u b ↔ Conditions s u b := by
    have eq := (earlierNotices a u q.time le).symm.trans
      ((congrArg (fun z => Notice.seen z u) same).trans (earlierNotices s.notices u q.time le))
    simp only [Conditions,Tested,dated,eq]
  have past (n) : Past {s with notices:=a} n (visible xs q.time) ↔
      Past s n (visible xs q.time) := by
    apply forall_congr'
    intro e
    apply forall_congr'
    intro m
    exact and_congr Iff.rfl (exists_congr fun b => check _ b (List.mem_filter.mp m).2)
  have eqV (ys) : Valid {s with notices:=a} q.time ys ↔ Valid s q.time ys := by
    simp only [Valid,Fresh,keys,dated,same]
  have now : q.time.through q.time=true := by simp [Moment.through]
  have both (k e) : replyAgain {s with notices:=a} xs q=some (k,e) ↔
      replyAgain s xs q=some (k,e) := by
    simp only [decision_iff,Facts,eqV,past,check q.time _ now]
    rfl
  cases old : replyAgain s xs q with
  | some z => exact (both ..).mpr old
  | none =>
    cases new : replyAgain {s with notices:=a} xs q with
    | none => rfl
    | some z => exact ((both ..).mp new).symm.trans old

end Dogma.DemandAgain

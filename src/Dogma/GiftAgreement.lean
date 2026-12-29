import Dogma.GiftAgreementEvidence



set_option autoImplicit false
namespace Dogma.GiftAgreement
open Replacement InnerGift GiftSeries




def pick (q : Request) (o : Offer) (ps : List Paper) : Option Paper :=
  (ps.filter (usable q o)).head?.bind fun p =>
    if evidence q o ps == Evidence.ofOption (some p.accepts) then some p else none

variable {q : Request} {o : Offer} {ps : List Paper} {p : Paper}

theorem picked (h : pick q o ps = some p) :
    p ∈ ps ∧ Usable q o p ∧ Agreed q o ps p.accepts := by
  unfold pick at h
  cases e : ps.filter (usable q o) with
  | nil => simp [e] at h
  | cons x xs =>
    have m : x ∈ ps.filter (usable q o) := e.symm ▸ List.Mem.head _
    have v := List.mem_filter.mp m
    simp only [e,List.head?,Option.bind] at h
    split at h
    · next k =>
      cases h
      exact ⟨v.1,(usable_iff ..).mp v.2,(fixed_iff ..).mp ((beq_iff_eq ..).mp k)⟩
    · contradiction

theorem pick_iff (q o ps a) :
    (∃ p, pick q o ps = some p ∧ p.accepts = a) ↔ Agreed q o ps a := by
  constructor
  · rintro ⟨p,h,rfl⟩
    exact (picked h).2.2
  intro h
  obtain ⟨p,m,u,_⟩ := h.1
  have member : p ∈ ps.filter (usable q o) := List.mem_filter.mpr ⟨m,(usable_iff ..).mpr u⟩
  have k := (fixed_iff ..).mpr h
  have allow : a ∈ (evidence q o ps).options := by rw [k]; cases a <;> decide
  cases e : ps.filter (usable q o) with
  | nil => simp [e] at member
  | cons x xs =>
    have inList : x ∈ ps.filter (usable q o) := e.symm ▸ List.Mem.head _
    obtain ⟨i,j⟩ := List.mem_filter.mp inList
    have same := (possible_iff ..).mp allow x i ((usable_iff ..).mp j)
    exact ⟨x,by simp [pick,e,same,k],same⟩

def document (o : Offer) (p : Paper) : Inner.GiftRecord :=
  ⟨o.terms.number,o.terms.about,o.terms.payment,p.expressed,
    ⟨o.terms.donor,o.terms.donee,o.terms.about.key,o.intent,p.accepts⟩⟩

def submit (q : Request) (o : Offer) (p : Paper) : Request :=
  {q with f:={q.f with gift:=some (document o p).will},reason:=.gift (document o p)}

theorem bound (f : Fits q o) (u : Usable q o p) :
    Bound (submit q o p).f (document o p) := by
  obtain ⟨_,_,_,_,_,_,id,d,t,_⟩ := f
  exact ⟨id,d,t,u.2.2.2.2.1,rfl⟩

theorem will (f : Fits q o) (u : Usable q o p) :
    (p.accepts = true → Gift (submit q o p).f (document o p).will) ∧
    (p.accepts = false → Offered (submit q o p).f (document o p)) := by
  have k := bound f u
  obtain ⟨_,_,d,c,_,i,_,s,_,who,whom,_⟩ := f
  have key := congrArg Bond.key s
  exact ⟨fun h => ⟨who,whom,key,i,h⟩,fun h => ⟨k,who,whom,key,i,h,d,c⟩⟩

variable {b : Book} {z : Row}



def Base (b : Book) (q : Request) :=
  GiftSeries.Received (outside b) q ∧ Distinct b ∧ Benefit.Compatible q.benefit q.f

theorem admitted_iff (f : Fits q o) (u : Usable q o p) :
    Admitted b (submit q o p) q.benefit ↔ Base b q := by
  constructor
  · intro h
    exact ⟨(GiftSeries.received_iff ..).mp ((GiftSeries.received_iff _ (submit q o p)).mpr h.payment),h.positions,h.agrees⟩
  rintro ⟨pay,ids,ag⟩
  refine ⟨(GiftSeries.received_iff ..).mp ((GiftSeries.received_iff _ q).mpr pay),ids,bound f u,?_,ag⟩
  cases e : p.accepts with
  | false => exact .inr ⟨_,rfl,(will f u).2 e⟩
  | true =>
    have zero : covered (submit q o p).f = 0 := by
      change covered q.f = 0
      simp [covered,f.2.2.1,f.2.2.2.1]
    have co : Coherent (submit q o p).f := by
      refine ⟨?_,by rw [zero]; exact Nat.zero_le _,?_,pay.sound,pay.different,pay.intact⟩
      · change ∀ d, q.f.own = some d → _
        simp [f.2.2.1]
      · intro g h
        cases h
        exact ⟨(will f u).1 e,zero⟩
    exact .inl (((original (submit q o p).f).mp ⟨pay.paid,pay.size,co⟩).1)

def posting (b : Book) (q : Request) (o : Offer) (ps : List Paper) : Option Row :=
  if fits q o then (pick q o ps).bind fun p =>
    record b (submit q o p) q.benefit
  else none

theorem posting_iff (b q o ps z) :
    posting b q o ps = some z ↔ Fits q o ∧
      ∃ p, pick q o ps = some p ∧ Entry b (submit q o p) q.benefit z := by
  unfold posting
  cases h : fits q o <;> simp [← fits_iff,h,Option.bind_eq_some,record_iff]

def label (a : Bool) : Stage := if a then .given else .intended

theorem classification (f : Fits q o) (u : Usable q o p)
    (h : record b (submit q o p) q.benefit = some z) : z.gift = label p.accepts := by
  cases e : p.accepts with
  | false => exact (intended_iff h).mpr ⟨_,rfl,(will f u).2 e⟩
  | true =>
    have k := ((record_iff ..).mp h).1
    have c : Clear (submit q o p).f := by
      rcases k.kind with c|⟨w,g,v⟩
      · exact c
      change Reason.gift (document o p) = Reason.gift w at g
      cases g
      exact False.elim (Bool.noConfusion (e.symm.trans v.2.2.2.2.2.1))
    have done := (giftOnly _ _ c (bound f u).2.2.2.2)
    exact (given_iff h).mpr ⟨_,rfl,bound f u,done.1,done.2.1,done.2.2.1,done.2.2.2,c.1,c.2.1⟩


theorem stage_iff (b q o ps a) :
    (∃ z, posting b q o ps = some z ∧ z.gift = label a) ↔
      Base b q ∧ Fits q o ∧ Agreed q o ps a := by
  constructor
  · rintro ⟨z,h,g⟩
    obtain ⟨f,p,k,entry⟩ := (posting_iff ..).mp h
    have u := (picked k).2.1
    have eq := (classification f u ((record_iff ..).mpr entry)).symm.trans g
    have same : p.accepts = a := by cases a <;> cases t : p.accepts <;> simp_all [label]
    exact ⟨(admitted_iff f u).mp entry.1,f,(pick_iff ..).mp ⟨p,k,same⟩⟩
  rintro ⟨base,f,s⟩
  obtain ⟨p,k,rfl⟩ := (pick_iff ..).mpr s
  have u := (picked k).2.1
  have ad := (admitted_iff f u).mpr base
  have yes : ∃ z, record b (submit q o p) q.benefit = some z := by
    rw [record,if_pos ((qualifies_iff ..).mpr ad)]
    exact ⟨_,rfl⟩
  obtain ⟨z,h⟩ := yes
  exact ⟨z,(posting_iff ..).mpr ⟨f,p,k,(record_iff ..).mp h⟩,classification f u h⟩

theorem blocked (h : evidence q o ps = .unknown ∨ evidence q o ps = .conflict) (b) :
    posting b q o ps = none := by
  cases e : posting b q o ps with
  | none => rfl
  | some z =>
    obtain ⟨_,p,k,_⟩ := (posting_iff ..).mp e
    have v := (fixed_iff ..).mpr (picked k).2.2
    rcases h with j|j <;> rw [j] at v <;> cases t : p.accepts <;> simp [t,Evidence.ofOption] at v



theorem exchange {r : Paper} (f : Fits q o) (u : Usable q o p) (t : Usable q o r)
    (s : p.accepts = r.accepts) (b) :
    record b (submit q o p) q.benefit = record b (submit q o r) q.benefit := by
  have eq : (submit q o p).f = (submit q o r).f := by simp [submit,document,s]
  have en : qualifies b (submit q o p) q.benefit = qualifies b (submit q o r) q.benefit :=
    Bool.eq_iff_iff.mpr (by rw [qualifies_iff,qualifies_iff,admitted_iff f u,admitted_iff f t])
  have g : stage (submit q o p) = stage (submit q o r) := by
    change (if InnerGift.fulfills (submit q o p).f (document o p) then _ else _) =
      (if InnerGift.fulfills (submit q o r).f (document o r) then _ else _)
    simp only [InnerGift.fulfills,(binds_iff ..).mpr (bound f u),
      (binds_iff ..).mpr (bound f t)]
    rw [eq]
  simp only [record,en,g,inner,eq]
  rfl



def Finding (b : Book) (q : Request) (o : Offer) (ps : List Paper) (z : Row) :=
  Fits q o ∧ ∃ p ∈ ps, Usable q o p ∧
    (∀ r ∈ ps, Usable q o r → r.accepts = p.accepts) ∧
    Entry b (submit q o p) q.benefit z

theorem finding_iff (b q o ps z) : posting b q o ps = some z ↔ Finding b q o ps z := by
  rw [posting_iff]
  apply and_congr_right
  intro f
  constructor
  · rintro ⟨p,k,h⟩
    obtain ⟨m,u,w⟩ := picked k
    have e := (fixed_iff ..).mpr w
    exact ⟨p,m,u,(possible_iff ..).mp (by rw [e]; cases p.accepts <;> decide),h⟩
  rintro ⟨p,m,u,all,h⟩
  have a : Agreed q o ps p.accepts := by
    refine ⟨⟨p,m,u,rfl⟩,?_⟩
    rintro ⟨r,i,v,j⟩
    rw [all r i v] at j
    cases s : p.accepts <;> simp [s] at j
  obtain ⟨r,k,s⟩ := (pick_iff ..).mpr a
  refine ⟨r,k,(record_iff ..).mp ?_⟩
  rw [exchange f (picked k).2.1 u s]
  exact (record_iff ..).mpr h

theorem invariant {rs : List Paper} (b)
    (same : ∀ p, Usable q o p → (p ∈ ps ↔ p ∈ rs)) :
    posting b q o ps = posting b q o rs := by
  apply sameOption
  intro z
  rw [finding_iff,finding_iff]
  unfold Finding
  exact and_congr_right fun _ =>
    ⟨fun ⟨p,i,u,j,h⟩ => ⟨p,(same p u).mp i,u,fun r t v => j r ((same r v).mpr t) v,h⟩,
     fun ⟨p,i,u,j,h⟩ => ⟨p,(same p u).mpr i,u,fun r t v => j r ((same r v).mp t) v,h⟩⟩

theorem payment (h : posting b q o ps = some z) :
    cash (outside b) q = some z.cash ∧ z.after.inside = b.inside ∧
    z.after.history = b.history ++ [q.f.act] ∧
    z.after.principal.units + q.f.paid = b.principal.units := by
  obtain ⟨f,p,_,e⟩ := (posting_iff ..).mp h
  have row := (record_iff ..).mpr e
  obtain ⟨n,_,hist,_⟩ := amounts row
  have ext := projects row
  refine ⟨ext,?_,hist,n⟩
  have postEq := (e.1.posted _).mpr e.2.1
  rw [← postEq]
  have no : (submit q o p).f.own = none := f.2.2.1
  cases j : b.inside <;> simp [post,balances,face,debit,no,j]

theorem noReplay {x : GiftSeries.Receipt} (h : cash (outside b) q = some x)
    (r : Request) (same : r.f.act.uid = q.f.act.uid) : cash x.after r = none := by
  obtain ⟨_,⟨_,_,d⟩,_⟩ := (cash_iff ..).mp h
  refine (cash_none ..).mpr fun paid => (fresh paid.history q.f.act ?_).1 same.symm
  rw [d]
  exact Joint.append.mpr (.inr (by simp))

theorem reading (h : posting b q o ps = some z) :
    z.quotation.right = .entitled q.f.paid ∧
    ((∃ t, z.quotation.detail=some t) ↔ LimitsMet q) ∧
    ((z.gift = .given ∧ z.explanation = ⟨.noTransfer,none⟩ ∧ Agreed q o ps true) ∨
     (z.gift = .intended ∧ z.explanation = ⟨.unreconciled,none⟩ ∧ Agreed q o ps false)) := by
  obtain ⟨f,p,k,e⟩ := (posting_iff ..).mp h
  have row := (record_iff ..).mpr e
  have g := classification f (picked k).2.1 row
  refine ⟨e.2.2.2.1.1,(cash_issued (payment h).1).2,?_⟩
  cases v : p.accepts <;> rw [v] at g
  · exact .inr ⟨g,(no_assent row g).2.2.2.2.2 .explanation (by decide),
      (pick_iff ..).mp ⟨p,k,v⟩⟩
  · exact .inl ⟨g,(conflict row (.inl g)).2.1,(pick_iff ..).mp ⟨p,k,v⟩⟩



theorem complete_iff (b q o ps) :
    (∃ z, posting b q o ps = some z ∧ z.gift=.given ∧ z.after.principal.units=0) ↔
      Base b q ∧ Fits q o ∧ Agreed q o ps true ∧ q.f.paid=b.principal.units := by
  constructor
  · rintro ⟨z,h,g,d⟩
    obtain ⟨a,f,v⟩ := (stage_iff _ _ _ _ true).mp ⟨z,h,g⟩
    have n := (payment h).2.2.2
    exact ⟨a,f,v,by omega⟩
  rintro ⟨a,f,v,n⟩
  obtain ⟨z,h,g⟩ := (stage_iff ..).mpr ⟨a,f,v⟩
  have t := (payment h).2.2.2
  exact ⟨z,h,g,by omega⟩

end Dogma.GiftAgreement

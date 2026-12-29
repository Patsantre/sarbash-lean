import Dogma.PurposeReturn

set_option autoImplicit false
namespace Dogma.Sale.PurposeReturn
open Signed

theorem facts {f v} (h : evaluate f = some v) :
    ∃ r, DealFacts f (closing f) r ∧ Restores f (closing f) v.back ∧
      describe f (closing f) r v.back = v := by
  obtain ⟨z,r,a,d,w,t⟩ := (evaluate_iff ..).mp h
  rw [(asOf_iff ..).mpr a]
  exact ⟨r,d,w,(describe_iff ..).mpr ⟨t,rfl⟩⟩

theorem purpose_iff {f v} (h : evaluate f = some v) :
    v.purpose = none ↔ ∃ e, Ends f e := by
  obtain ⟨r,_,_,q⟩ := facts h
  rw [←q]
  simp only [describe,←closing_iff]
  cases closing f <;> simp

theorem ended_iff {f v} (h : evaluate f = some v) (e : Stamp) :
    v.endedBy = some e ∧ v.purpose = none ∧ v.forward = none ↔ Ends f e := by
  obtain ⟨r,_,_,q⟩ := facts h
  rw [←q,←closing_iff]
  constructor
  · exact fun a => a.1
  · intro a; simp [describe,a]



theorem ground_iff {f v} (h : evaluate f = some v) :
    v.purpose = some (transfer f.sale.terms,fee f.sale.terms) ↔ ¬ ∃ e, Ends f e := by
  obtain ⟨r,_,_,q⟩ := facts h
  rw [←q,←continuing_iff]
  cases t : closing f <;> simp [describe,t]

theorem forward_iff {f v} (h : evaluate f = some v) :
    v.forward = some (transfer f.sale.terms) ↔
      (¬ ∃ e, Ends f e) ∧ v.goods.openAmount ≠ 0 := by
  obtain ⟨r,_,_,q⟩ := facts h
  rw [←q,←continuing_iff]
  cases t : closing f <;> by_cases n : r.article.openAmount = 0 <;> simp [describe,t,n]

theorem owner_iff {f v} (h : evaluate f = some v) :
    v.owner = f.sale.terms.buyer ↔ Acquired f (closing f) ∧ backs f = [] := by
  obtain ⟨r,d,_,q⟩ := facts h
  have ne : f.sale.terms.seller ≠ f.sale.terms.buyer :=
    (formed ((read_iff f.drafts (ledger f (closing f)) r).mpr ⟨d.1,d.2.1⟩)).2.1
  rw [←q,←transferred_iff]
  cases g : transferred f (closing f) <;> by_cases j : backs f = [] <;> simp [describe,g,j,ne]



theorem acquisition_iff {f v} (h : evaluate f = some v) :
    v.acquiredFrom = some (transfer f.sale.terms) ↔
      creates f.sale.signatures f.drafts f.sale.terms transfer ∧
      creates f.sale.signatures f.drafts f.sale.terms fee ∧ Acquired f (closing f) := by
  obtain ⟨r,d,_,q⟩ := facts h
  obtain ⟨a,b⟩ := origin d
  rw [←q]
  simp [describe,transferred_iff,a,b]


theorem owner_owes_iff (f : File) (b : Bond) :
    (∃ v, evaluate f = some v ∧ v.purpose = none ∧ v.forward = none ∧
      v.owner = f.sale.terms.buyer ∧ v.back = .owed b) ↔
    ∃ e r, Ends f e ∧ DealFacts f (some e) r ∧ Chronology f e ∧ Acquired f (some e) ∧
      backs f = [] ∧ b = obligation (record f e) := by
  constructor
  · rintro ⟨v,q,_,_,_,k⟩
    obtain ⟨r,d,w,_⟩ := facts q
    rw [k,Restores] at w
    obtain ⟨e,t,g,a,j,o⟩ := w
    rw [t] at d a
    exact ⟨e,r,(closing_iff ..).mp t,d,g,a,j,o⟩
  · rintro ⟨e,r,t,d,g,a,j,o⟩
    have m : Restores f (some e) (.owed b) := ⟨e,rfl,g,a,j,o⟩
    have p := (transferred_iff ..).mpr a
    refine ⟨describe f (some e) r (.owed b), (evaluate_iff ..).mpr
      ⟨some e,r,t,d,m,((describe_iff ..).mp rfl).1⟩,?_⟩
    simp [describe,p,j]

theorem performed_iff (f : File) (b : Bond) (x : Item ActionOnAsset) :
    (∃ v, evaluate f = some v ∧ v.purpose = none ∧ v.forward = none ∧
      v.owner = f.sale.terms.seller ∧ v.back = .performed b x) ↔
    ∃ e r, Ends f e ∧ DealFacts f (some e) r ∧ Chronology f e ∧ Acquired f (some e) ∧
      backs f = [x] ∧ Delivered f.sale.terms x ∧ b = obligation (record f e) := by
  constructor
  · rintro ⟨v,q,_,_,_,k⟩
    obtain ⟨r,d,w,_⟩ := facts q
    rw [k,Restores] at w
    obtain ⟨e,t,g,a,j,i,o⟩ := w
    rw [t] at d a
    exact ⟨e,r,(closing_iff ..).mp t,d,g,a,j,i,o⟩
  · rintro ⟨e,r,t,d,g,a,j,i,o⟩
    have m : Restores f (some e) (.performed b x) := ⟨e,rfl,g,a,j,i,o⟩
    refine ⟨describe f (some e) r (.performed b x), (evaluate_iff ..).mpr
      ⟨some e,r,t,d,m,((describe_iff ..).mp rfl).1⟩,?_⟩
    simp [describe,j]

theorem without_title_iff {f v e} (h : evaluate f = some v) (t : Ends f e) :
    v.back = .outsideExample ↔ ¬ Acquired f (some e) := by
  obtain ⟨r,_,w,_⟩ := facts h
  rw [(closing_iff ..).mpr t] at w
  cases k : v.back <;> rw [k] at w <;> simp [Restores] at w ⊢ <;> simp [w.2.1]

theorem no_second (f : File) (many : 1 < (backs f).length) : evaluate f = none := by
  cases q : evaluate f with
  | none => rfl
  | some v =>
    obtain ⟨r,_,w,_⟩ := facts q
    cases k : v.back <;> rw [k,Restores] at w
    · simp [w.2] at many
    · obtain ⟨_,_,_,_,j⟩ := w; simp [j] at many
    · obtain ⟨_,_,_,_,j,_⟩ := w; simp [j] at many
    · obtain ⟨_,_,_,_,j,_⟩ := w; simp [j] at many


theorem exhausted {f z r} (d : DealFacts f z r) (a : Receipt (ledger f z)) :
    r.article = ⟨1,0,0⟩ := by
  have u := (sale_iff ..).mpr d.2.1
  have x := (received_iff ..).mpr a.1
  unfold run at u
  split at u <;> try contradiction
  cases u
  simp only [balance,x]
  rfl



theorem reverse_debt {f v b} (h : evaluate f = some v) (o : v.back = .owed b) :
    let s := f.sale.terms
    ∃ e, Ends f e ∧ b.deal = s.deal ∧ b.source = e.uid ∧ b.key = e.uid ∧
      b.key ≠ s.articleKey ∧ b.key ≠ s.priceKey ∧ b.basis = .derived s.origin ∧
      Owes b s.buyer s.seller .doAct (.thing s.thing) 1 ∧
      v.owner = s.buyer ∧ v.goods = ⟨1,0,0⟩ ∧ v.forward = none ∧ v.purpose = none := by
  obtain ⟨r,d,w,q⟩ := facts h
  rw [o,Restores] at w
  obtain ⟨e,t,g,a,j,rfl⟩ := w
  have u := exhausted d a.1
  have p := (transferred_iff ..).mpr a
  obtain ⟨_,_,_,_,_,_,_,_,n,m⟩ := g
  refine ⟨e,(closing_iff ..).mp t,rfl,rfl,rfl,n,m,rfl,⟨rfl,rfl,rfl,rfl,rfl⟩,?_⟩
  rw [←q]
  rw [t] at p
  simp [describe,j,p,u,t]



theorem remedy_iff {f v} (h : evaluate f = some v) :
    (∃ b, v.back = .owed b) ↔ v.purpose = none ∧ v.owner = f.sale.terms.buyer := by
  rw [purpose_iff h,owner_iff h]
  obtain ⟨r,_,w,_⟩ := facts h
  constructor
  · rintro ⟨b,k⟩
    rw [k,Restores] at w
    obtain ⟨e,t,_,a,j,_⟩ := w
    exact ⟨⟨e,(closing_iff ..).mp t⟩,a,j⟩
  · rintro ⟨⟨e,t⟩,a,j⟩
    rw [(closing_iff ..).mpr t] at w a
    cases k : v.back <;> rw [k] at w <;> simp [Restores,a,j] at w
    exact ⟨_,rfl⟩


theorem before_document (f : File) (p : Item Document)
    (future : f.sale.atTime.earlier p.time = true) :
    evaluate {f with paper := some p} = evaluate {f with paper := none} := by
  have later : ¬ p.time.through f.sale.atTime = true := by
    simp only [Moment.before_iff,Moment.through_iff] at *
    omega
  have old : closing {f with paper := some p} = none := by
    rw [continuing_iff]
    rintro ⟨_,x,k,g,_⟩
    simp at k
    subst x
    exact later g.2.2.2.2.2.2.2
  simp only [evaluate,old]
  rfl

def archive (f : File) (e : Stamp) : HandBack.File :=
  ⟨f.drafts,{record f e with acts := f.acts},[],true⟩

def Return.unpaid : Return → Option Bond
  | .owed b => some b
  | _ => none



theorem handBack {f v e} (h : evaluate f = some v) (t : Ends f e)
    (a : Acquired f (some e)) :
    HandBack.decideFile (archive f e) =
      some (⟨v.owner,v.back.unpaid,false⟩,
        if backs f = [] then HandBack.AtReturn.waiting else .free) := by
  obtain ⟨r,d,w,q⟩ := facts h
  rw [(closing_iff ..).mpr t] at d w q
  have x : Signed.read f.drafts (record f e).sale = some r :=
    (read_iff ..).mpr ⟨d.1,d.2.1⟩
  have run : Sale.run (record f e).sale = some r := (sale_iff ..).mpr d.2.1
  have paid := exhausted d a.1
  have one : HandBack.single (record f e).sale = true := (receipt_iff ..).mpr a.1
  have ne := (formed x).2.1
  have req : required (record f e) Faith.writer = true := by
    simp [required,Faith.duty,Faith.general,Faith.reciprocal,ne,Faith.writer,Faith.applies]
  have ac := (transferred_iff ..).mpr a
  have cg : Chronology f e := by
    cases k : v.back <;> rw [k] at w <;> simp [Restores] at w <;> exact w.1
  have windOk : wind (record f e) = true := by
    have z := (sequence_iff ..).mpr cg
    simp only [sequence,Bool.and_eq_true] at z
    exact z.1.1
  have seen : HandBack.seen (archive f e) = record f e := rfl
  have notes : HandBack.notes (archive f e) = [] := rfl
  have dr : (record f e).acts = backs f := rfl
  have own : v.owner = if backs f = [] then f.sale.terms.buyer else f.sale.terms.seller := by
    rw [←q]; simp [describe,ac]
  rw [own,HandBack.answer_iff,seen,notes]
  refine ⟨?_,⟨r,(Signed.ended_iff ..).mpr ⟨cg.2.1,?_,x,?_,req⟩⟩,?_⟩
  all_goals
    cases k : v.back <;> rw [k] at w <;> simp [Restores,a] at w
    · obtain ⟨_,j,rfl⟩ := w
      simp [HandBack.admissible,one,dr,j,assess,run,windOk,paid,HandBack.condition,
        pending,adverse,Return.unpaid,archive]
      <;> try rfl
    · rename_i b y
      obtain ⟨_,j,i,rfl⟩ := w
      have time := ((back_visible f y).mp (by rw [j]; simp)).2
      have pass : givingBack (record f e).sale.terms y = true := (back_iff ..).mpr i
      have no : burden (record f e).sale.terms y = false := by simp [burden,i.2.2.2.2]
      have tm : y.time.through (record f e).cutoff = true := time
      simp [HandBack.admissible,one,dr,j,assess,run,windOk,paid,HandBack.condition,
        pending,adverse,Return.unpaid,archive,pass,no,tm,separateParty]
      <;> try rfl

end Dogma.Sale.PurposeReturn

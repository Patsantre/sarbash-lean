import Dogma.AuthorityThenWarranty




set_option autoImplicit false
namespace Dogma.Cession.AuthorityThen.Pool
open Holder.Document Warranty Warranty.Classification

def copies (q : Inquiry) (other : List Roll) :=
  q.target.roll :: (q.previous.toList.map Sale.roll ++ other)


def one (q : Inquiry) (r : Roll) : Inquiry :=
  ⟨q.initial,{q.target with roll:=r},q.previous.map fun a => {a with roll:=r}⟩

def clear (q : Inquiry) (k : Moment) (w : Concern) (r : Roll) :=
  q.previous.all (fun a => power a.doc r k != some false) &&
    (w != .authority || power q.target.doc r k != some true)

def Consistent (q : Inquiry) (k : Moment) (w : Concern) (r : Roll) :=
  (∀ a, q.previous=some a → power a.doc r k ≠ some false) ∧
  (w=.authority → power q.target.doc r k ≠ some true)

theorem clear_iff (q k w r) : clear q k w r=true ↔ Consistent q k w r := by
  cases e : q.previous <;> by_cases c : w=.authority <;>
    simp [clear,Consistent,e,c,Option.all]

def proved (q : Inquiry) (rs : List Roll) (k : Moment) (w : Concern) :=
  rs.any (fun r => supports (one q r) k w) && rs.all (clear q k w)

def Proven (q : Inquiry) (rs : List Roll) (k : Moment) (w : Concern) :=
  (∃ r ∈ rs, Supported (one q r) k w) ∧ (∀ r ∈ rs, Consistent q k w r)

theorem proved_iff (q rs k w) : proved q rs k w=true ↔ Proven q rs k w := by
  simp [proved,Proven,List.any_eq_true,List.all_eq_true,clear_iff,supports_iff]

def query (q : Inquiry) (rs : List Roll) (k cut seen : Moment) (p : Policy) (w : Concern) :=
  let d := q.target.doc.m.date
  if d.through cut && cut.through seen && d.through k && k.through seen && proved q rs k w
  then [route q.target.doc.m p.scope p.voice w] else []

theorem query_iff (q rs k cut seen p w x) :
    x ∈ query q rs k cut seen p w ↔
      q.target.doc.m.date.through cut=true ∧ cut.through seen=true ∧
      q.target.doc.m.date.through k=true ∧ k.through seen=true ∧
      Proven q rs k w ∧ x=route q.target.doc.m p.scope p.voice w := by
  unfold query
  dsimp only
  split <;> rename_i h <;> simp only [Bool.and_eq_true,proved_iff,and_assoc] at h
  · obtain ⟨a,b,c,d,f⟩ := h
    simp only [a,b,c,d,f,true_and,List.mem_cons,List.not_mem_nil,or_false]
  · simp only [List.not_mem_nil,false_iff]
    exact fun g => h ⟨g.1,g.2.1,g.2.2.1,g.2.2.2.1,g.2.2.2.2.1⟩

theorem witness (q rs k cut seen p w x) :
    x ∈ query q rs k cut seen p w ↔
      (∃ r ∈ rs, x ∈ ask (one q r) k cut seen p w) ∧ (∀ r ∈ rs, Consistent q k w r) := by
  simp only [query_iff,ask_iff,Proven]
  constructor
  · rintro ⟨h,j,t,u,⟨⟨r,mem,v⟩,n⟩,eq⟩
    exact ⟨⟨r,mem,h,j,t,u,v,eq⟩,n⟩
  · rintro ⟨⟨r,mem,h,j,t,u,v,eq⟩,n⟩
    exact ⟨h,j,t,u,⟨⟨r,mem,v⟩,n⟩,eq⟩

def readList (q : Inquiry) (rs : List Roll) (k cut seen : Moment) (p : Policy) :=
  (match q.previous with
    | none => []
    | some a => query q rs k cut seen p (.prior a.doc.m)) ++
    query q rs k cut seen p .authority

def evaluate (q : Inquiry) (k cut seen : Moment) (p : Policy) (other : List Roll := []) :=
  readList q (copies q other) k cut seen p

theorem exact (q k cut seen p extra x) :
    x ∈ evaluate q k cut seen p extra ↔
      q.target.doc.m.date.through cut=true ∧ cut.through seen=true ∧
      q.target.doc.m.date.through k=true ∧ k.through seen=true ∧
      ∃ w, Proven q (copies q extra) k w ∧ x=route q.target.doc.m p.scope p.voice w := by
  rw [evaluate,readList,Joint.append]
  constructor
  · rintro (h|h)
    · cases g : q.previous <;> rw [g] at h
      · cases h
      · obtain ⟨l,m,n,a,b,c⟩ := (query_iff ..).mp h
        exact ⟨l,m,n,a,_,b,c⟩
    · obtain ⟨l,m,n,a,b,c⟩ := (query_iff ..).mp h
      exact ⟨l,m,n,a,_,b,c⟩
  · rintro ⟨l,m,n,a,w,b,c⟩
    obtain ⟨r,_,h⟩ := b.1
    have d := h.2.2
    cases w <;> simp only at d
    case authority => exact .inr ((query_iff ..).mpr ⟨l,m,n,a,b,c⟩)
    case prior =>
      obtain ⟨u,v,rfl⟩ := d
      cases eq : q.previous with
      | none => simp [one,eq] at v
      | some y =>
        simp only [one,eq,Option.map,Option.some.injEq] at v
        subst u
        exact .inl ((query_iff ..).mpr ⟨l,m,n,a,b,c⟩)
    all_goals contradiction

end Dogma.Cession.AuthorityThen.Pool

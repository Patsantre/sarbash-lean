import Dogma.PledgePool
set_option autoImplicit false

namespace Dogma.Personal.Transfer.Collateral




inductive Status where
  | noTitle
  | unclear
  | different
  | otherTerms
  | outside
  | sameParty
  | impossible
  | resolved
  deriving Repr, DecidableEq

structure Case where
  reading : Exceptions.Reading
  payment : Fund
  claim : Volume.Claim
  paid : Papers.Parts
  clauses : List Exceptions.Clause
  cut : Moment

def titleOf (b : Case) :=
  Papers.convey b.reading b.payment b.claim b.paid b.clauses b.cut

def clause (b : Case) (i : Exceptions.Issue) :=
  Exceptions.retains b.reading b.payment.i i b.clauses



def other (b : Case) (g : Scope) :=
  g.lien.provider != b.payment.i.surety && g.lien.provider != b.payment.primary.b.creditor

theorem other_iff (b g) :
    other b g=true ↔ g.lien.provider≠b.payment.i.surety ∧
      g.lien.provider≠b.payment.primary.b.creditor := by simp [other]

def verdict (b : Case) (g : Scope) : Status :=
  if clause b .title=none then .unclear
  else match titleOf b with
    | none => .noTitle
    | some z =>
      if z.terms.security≠some g.lien.id ∨ z.successor.key≠g.lien.secured then .different
      else match clause b .security with
        | none => .unclear
        | some false => .otherTerms
        | some true =>
          if !other b g then .sameParty
          else if z.held+z.successor.units<g.maximum then .outside
          else if (interests z g).isEmpty then .impossible else .resolved

def quotes (b : Case) (g : Scope) (v : Test) (n : Nat) : List Sale :=
  match titleOf b with
  | some z =>
    if clause b .security=some true ∧ other b g=true then (interests z g).map (distribute v z n)
    else []
  | none => []

theorem quoted (b g v n r) :
    r ∈ quotes b g v n ↔
      ∃ z, titleOf b=some z ∧ clause b .security=some true ∧ other b g=true ∧
        Covered z g r.interest ∧ Feasible v z n r := by
  cases h : titleOf b with
  | none => simp [h,quotes]
  | some z =>
    simp only [h,quotes,Option.some.injEq]
    split
    · rename_i c
      rw [List.mem_map]
      constructor
      · rintro ⟨a,u,rfl⟩
        exact ⟨z,rfl,c.1,c.2,(extent_iff ..).mp u,(distribution v z n (distribute v z n a)).mp rfl⟩
      rintro ⟨_,rfl,_,_,a,t⟩
      exact ⟨_,(extent_iff ..).mpr a,(distribution ..).mpr t⟩
    · rename_i nc; simp [←and_assoc,nc]

theorem accepts (b g v n) :
    verdict b g=.resolved ↔ ∃ r, r ∈ quotes b g v n := by
  cases h : titleOf b with
  | none =>
    simp [verdict,h,quotes]
    split <;> simp
  | some z =>
    have title : clause b .title=some true := ((Papers.convey_iff ..).mp h).2.1
    simp only [verdict,title,h,quotes]
    cases c : clause b .security with
    | none => simp; split <;> simp
    | some k =>
      cases k with
      | false => simp; split <;> simp
      | true =>
        simp only [Option.some.injEq,true_and]
        by_cases good : other b g=true
        case neg => simp [good]; split <;> simp
        simp only [good,if_true,Bool.not_true, Bool.false_eq_true,if_false]
        cases w : interests z g with
        | nil =>
          by_cases id : z.terms.security=some g.lien.id <;>
            by_cases matchK : z.successor.key=g.lien.secured <;>
            by_cases gt : z.held+z.successor.units<g.maximum <;> simp [List.isEmpty,id,matchK,gt]
        | cons a as =>
          have fact : a ∈ interests z g := by rw [w]; exact .head _
          obtain ⟨i,j,ub,vb,t,_⟩ := (extent_iff ..).mp fact
          have small : ¬ z.held+z.successor.units<g.maximum := by omega
          simp [i,j,small,List.isEmpty]
          exact ⟨_,Or.inl rfl⟩

theorem onRight (b g v n r) (q : r ∈ quotes b g v n) :
    ∃ z, (Cession.change b.payment.primary (entry b.payment) b.cut true).map
        Comparison.effect=some z ∧ z.successor.units=b.payment.paid.attributed ∧
      z.terms.security=some g.lien.id ∧ r.toNew≤b.payment.paid.attributed ∧
      r.toNew+r.toOld≤g.maximum ∧ r.toNew+r.toOld+r.unused=n ∧
      (v=.allClaims → 0<r.toNew → r.toOld=z.held) := by
  obtain ⟨z,ok,_,_,⟨i,_,u,w,t,_⟩,a,s,k,_,safe,_⟩ := (quoted ..).mp q
  have c := ((cross ..).mp ok).2.2.2
  have legal := (title ..).mpr ((Papers.convey_iff ..).mp ok).2.2
  have money := (extent _ _ _ legal).2.2.2.2.2.2.1
  refine ⟨z,c,money,i,by omega,by omega,by omega,?_⟩
  intro literal
  specialize safe literal
  omega

theorem excludes (b : Case) (g : Scope) (v n)
    (h : g.lien.provider=b.payment.i.surety ∨ g.lien.provider=b.payment.primary.b.creditor) :
    quotes b g v n=[] ∧ verdict b g≠.resolved := by
  have bad : ¬other b g=true := by
    rw [other_iff]
    exact fun a => h.elim a.1 a.2
  have q : quotes b g v n=[] := by
    unfold quotes
    cases titleOf b <;> simp [bad]
  exact ⟨q,fun eq => by simpa [q] using (accepts b g v n).mp eq⟩

theorem reliance (b : Case) (g : Scope) (x : Lost.Link)
    (sameP : x.p=b.payment.i.surety) (sameK : x.b.creditor=b.payment.primary.b.creditor)
    (grant : x.grantor=g.lien.provider) (linked : Lost.linked x=true) : other b g=true := by
  obtain ⟨h,_,_,_,_,k,_⟩ := (Lost.ties x).mp linked
  rw [other_iff,←sameP,←sameK,←grant]
  exact ⟨Ne.symm h,k⟩

end Dogma.Personal.Transfer.Collateral

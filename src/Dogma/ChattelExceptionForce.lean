import Dogma.ChattelPrice




set_option autoImplicit false
namespace Dogma.Redress.Chattel.Price.Authority
open Exchange

def controls (p : Bool) (r : Batch.Rule) :=
  if p || r.agreed.isNone then r else {r with special := none}

def choose (p : Bool) (s : Sale) := {s with rule := controls p s.rule}

def Excepted (p : Bool) (r : Batch.Rule) :=
  (r.special = some true ∧ (p = true ∨ r.agreed = none)) ∨
  (r.agreed = some true ∧ (p = false ∨ r.special = none))

theorem controls_iff (p r) : Batch.exempt (controls p r) = true ↔ Excepted p r := by
  obtain ⟨u,v,b⟩ := r
  cases u <;> cases v <;> cases p <;> simp [Excepted,controls,Batch.exempt_iff]

def Enough (s : Sale) (t : Batch.Totals) := (t.taken + 1) * s.price.units ≤ t.paid

theorem passes (p s t) : Permit (choose p s) t ↔ Excepted p s.rule ∨ Enough s t := by
  rw [Permit,← Batch.exempt_iff]
  exact or_congr (controls_iff ..) Iff.rfl

theorem different (r : Batch.Rule) :
    Batch.exempt (controls true r) ≠ Batch.exempt (controls false r) ↔
    ∃ a b, r.special = some a ∧ r.agreed = some b ∧ a ≠ b := by
  obtain ⟨u,v,n⟩ := r
  cases u <;> cases v <;> simp [controls,Batch.exempt,Option.orElse]

def casesAt (force : Evidence) (m : When) (v : Control) (f : File) (s : Sale)
    (h : Holding) (r : Request) (es : Batch.Entries) :=
  force.options.map fun p => (p,hear m v f (choose p s) h r es)

theorem retained (m v f s h r es) :
    casesAt .yes m v f s h r es = [(true,hear m v f s h r es)] := rfl

theorem empty_iff (force m v f s h r es) :
    casesAt force m v f s h r es = [] ↔ force = .conflict := by
  cases force <;> simp [casesAt,Evidence.options,Evidence.allows]

theorem branches (e m v f s h r es p y) :
    (p,y) ∈ casesAt e m v f s h r es ↔
    e.allows p = true ∧ hear m v f (choose p s) h r es = y := by
  simp only [casesAt,List.mem_map,Evidence.option_iff,Prod.mk.injEq]
  exact ⟨fun ⟨_,a,rfl,q⟩ => ⟨a,q⟩,fun ⟨a,q⟩ => ⟨p,a,rfl,q⟩⟩

def AtCourt (m v f) (s : Sale) (h r es w) (t : Batch.Totals) :=
  Origin f s es ∧ ∃ u, s.x.filed = some u ∧ s.price.object = .money s.currency ∧
    (∃ n, Batch.Compatible (terms s) es f.cut ∧ Received s.x.debt f.cut es 0 ∧
      Received s.price f.cut es n) ∧
    Batch.Compatible (terms s) es (date m f u) ∧
    Received s.x.debt (date m f u) es t.taken ∧ Received s.price (date m f u) es t.paid ∧
    order v .pending f [s.x] s.x h r = some w

theorem grant (e m v f s h r es p w) :
    (p,some (.grant w)) ∈ casesAt e m v f s h r es ↔
    e.allows p = true ∧ ∃ t, AtCourt m v f s h r es w t ∧ (Excepted p s.rule ∨ Enough s t) := by
  rw [branches,grant_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨k,u,a,b,c,⟨t,d,i,j,g⟩,z⟩
    exact ⟨t,⟨k,u,a,b,c,d,i,j,z⟩,(passes ..).mp g⟩
  rintro ⟨t,⟨k,u,a,b,c,d,i,j,z⟩,g⟩
  exact ⟨k,u,a,b,c,⟨t,d,i,j,(passes ..).mpr g⟩,z⟩

theorem reduce (m v f s h r es w t) (a : AtCourt m v f s h r es w t) (p : Bool) :
    hear m v f (choose p s) h r es =
      some (if Batch.exempt (controls p s.rule) || decide ((t.taken+1)*s.price.units ≤ t.paid)
        then .grant w else .blocked) := by
  obtain ⟨data,u,d,b,⟨n,o,l,z⟩,q,k,y,why⟩ := a
  let x := choose p s
  have g : aligned f x es = true := (aligned_iff ..).mpr data
  have endAt : Batch.totals (terms x) es f.cut = some ⟨0,n⟩ :=
    (Batch.totals_iff ..).mpr ⟨o,l,z⟩
  have cut : Batch.totals (terms x) es (date m f u) = some t :=
    (Batch.totals_iff ..).mpr ⟨q,k,y⟩
  have same : Batch.filterClaim .accepted (terms x) .buyer x.rule es t (date m f u) {} 1 =
      (Batch.exempt (controls p s.rule) || decide ((t.taken+1)*s.price.units ≤ t.paid)) := by
    apply Bool.eq_iff_iff.mpr
    rw [filter]
    change Permit (choose p s) t ↔ _
    rw [passes,Bool.or_eq_true,controls_iff,decide_eq_true_eq]
    rfl
  change x.x.filed = some u at d
  change x.price.object = .money x.currency at b
  change order v .pending f [x.x] x.x h r = some w at why
  change hear m v f x h r es = _
  simp [hear,g,d,b,endAt,cut,why,same]
  split <;> rfl

theorem change (m v f s h r es w t) (ok : AtCourt m v f s h r es w t) :
    hear m v f (choose true s) h r es ≠ hear m v f (choose false s) h r es ↔
      ¬ Enough s t ∧ ∃ a b, s.rule.special = some a ∧ s.rule.agreed = some b ∧ a ≠ b := by
  rw [reduce _ _ _ _ _ _ _ _ _ ok,reduce _ _ _ _ _ _ _ _ _ ok,← different]
  unfold Enough
  cases Batch.exempt (controls true s.rule) <;> cases Batch.exempt (controls false s.rule) <;>
    by_cases z : (t.taken + 1) * s.price.units ≤ t.paid <;> simp [z]

end Dogma.Redress.Chattel.Price.Authority

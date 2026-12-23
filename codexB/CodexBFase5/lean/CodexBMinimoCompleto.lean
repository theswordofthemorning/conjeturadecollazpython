import CodexBBalanceReal

/- Codex B · El mínimo combinado de las V es el segundo nombre
   de la lista completa. El primero siempre es 1. -/
namespace CodexBMinimoCompleto
open Salidas CodexBComponente CodexBListaCompleta CodexBTestUves
open CodexBMenorContraejemplo CodexBMinimoFranja IgualdadIdentitaria
variable {x y k b : ℕ}

theorem uno (h : 1≤b) : Libre b 1 := ⟨by decide,h,by intros;omega⟩

theorem resuelto (h : 2≤k) (p : 0<x) :
    ¬Pendiente k x ↔ Une (2^k-1) x 1 := by
  rw [exacto h]
  constructor
  · intro q
    have l : ∀ i, iterar i x<2^k := fun i=>lt_of_not_ge (fun g=>q (.inl ⟨p,i,g⟩))
    have t : LlegaA1 x := by by_contra t;exact q (.inr ⟨p,t⟩)
    obtain ⟨i,e⟩ := CodexBEntrada.llega (by exact ⟨1,rfl⟩ : CodexBEntrada.Periodico 1)
      ((llega_a_1_iff _).mp t)
    exact (show Ruta (2^k-1) x 1 from ⟨i,e,fun j _=>by have := l j;omega⟩).une
  intro q
  have t := (llega_a_1_iff _).mpr q.clase
  rintro (⟨_,i,l⟩|⟨_,g⟩)
  · obtain ⟨z,⟨d,e,u⟩,⟨f,r,_⟩⟩ := q
    rcases le_total i d with g|g
    · have := u i g;have := h.trans_lt Nat.lt_two_pow_self;omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le g
    rw [sumar,e,←r,←sumar] at l
    have v := dos (f+j)
    have w := h.trans_lt Nat.lt_two_pow_self
    omega
  exact g t

theorem primero (h : 2≤k) : 1<M k := by
  have s := (CodexBMenorContraejemplo.dato k).1
  by_contra! a
  have t := CodexBMenorContraejemplo.dato k
  rw [show M k=1 by omega] at t
  have := h.trans_lt Nat.lt_two_pow_self
  exact (resuelto h (by decide : 0<1)).mpr (.refl (by omega)) t

theorem libre (h : 2≤k) : Libre (2^k-1) (M k) := by
  have p := CodexBMenorContraejemplo.dato k
  have u := CodexBMenorContraejemplo.interior h
  refine ⟨p.1,by omega,?_⟩
  intro y t l w
  have q : ¬Pendiente k y := fun a=>l.not_ge (CodexBMenorContraejemplo.cota a)
  exact (resuelto h p.1).mpr (w.trans ((resuelto h t).mp q)) p

theorem segundo (h : 2≤k) (v : 1<x) (g : Libre (2^k-1) x) : M k≤x := by
  apply CodexBMenorContraejemplo.cota
  by_contra u
  exact g.2.2 1 (by decide) v ((resuelto h g.1).mp u)

theorem exacto (h : 2≤k) :
    x=M k ↔ x∈lista (2^k-1) ∧ 1<x ∧ ∀ y∈lista (2^k-1), 1<y → x≤y := by
  constructor
  · rintro rfl
    exact ⟨mem.mpr (libre h),primero h,fun _ m l=>segundo h l (mem.mp m)⟩
  rintro ⟨a,p,u⟩
  exact le_antisymm (u _ (mem.mpr (libre h)) (primero h)) (segundo h p (mem.mp a))

end CodexBMinimoCompleto

#print axioms CodexBMinimoCompleto.resuelto
#print axioms CodexBMinimoCompleto.libre
#print axioms CodexBMinimoCompleto.exacto

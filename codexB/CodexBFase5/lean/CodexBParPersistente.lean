import CodexBParExacto
import CodexBPruebaUnica

/- Codex B · Durante toda la racha los ganadores son exactamente
   los dos orígenes que llegaron por las dos ramas de la V inicial. -/
namespace CodexBParPersistente
open Salidas Reinicios PrecioCamino PrecioInverso CodexBParExacto
open CodexBReservaPrecio CodexBVentanaImpar
variable {x z i v e s : ℕ}

theorem sin_pares (g : RelojPar.banda 0 (Y v) z) : z=Y v := by
  simp only [RelojPar.banda,pow_zero,one_mul] at g
  omega

theorem reserva (v : ℕ) : Reserva 16 (Y v) := by
  intro e z c
  by_cases h : e=0
  · subst e
    rw [sin_pares c,pow_zero,one_mul]
  exact (estricto (by omega) c).le

theorem empate (p : 2^s∣Y v+1) :
    Gana 16 s (Y v) x ↔ x=X v ∨ x=3*X v := by
  constructor
  · rintro ⟨f,g⟩
    rw [sumar] at f
    obtain ⟨a,b⟩ := p
    have t := RelojPar.estrecha b f
    let k := peso s (iterar 16 x)
    let h := s-k
    have u : 3^s=3^k*3^h := by rw [←pow_add,Nat.add_sub_of_le (Cota.tope _ _)]
    rw [ultimo,conserva (reserva v) ⟨_,b⟩,u,mul_assoc] at g
    have price : bruto 16 x=3^h*minimo 16 (Y v) :=
      Nat.eq_of_mul_eq_mul_left (show 0<3^k by positivity) g
    by_cases l : h=0
    · change RelojPar.banda h _ _ at t
      rw [l] at t price
      rw [pow_zero,one_mul] at price
      exact (exactos v x).mp ⟨sin_pares t,price⟩
    have j := estricto (by omega : 0<h) t
    exact (j.not_ge ((menor 16 x).trans price.le)).elim
  intro r
  obtain ⟨a,b⟩ := (exactos v x).mpr r
  exact ganadora (reserva v) p a b

theorem vertice (v : ℕ) : iterar 15 (X v)=2*Y v ∧
    3*iterar 15 (3*X v)+1=2*Y v := by
  have e : 3*X v=25083+2^15*(6*v) := by unfold X;ring
  have t : X v=8361+2^15*(2*v) := by unfold X;ring
  rw [e,t,(alzar 15 _ _).1,(alzar 15 _ _).1,show iterar 15 8361=15070 by decide +kernel,
      show iterar 15 25083=5023 by decide +kernel,show peso 15 8361=10 by decide +kernel,
      show peso 15 25083=8 by decide +kernel]
  unfold Y
  exact ⟨by ring,by ring⟩

theorem se_encuentran (v : ℕ) : (∀ i<16, iterar i (X v)≠iterar i (3*X v)) ∧
    iterar 16 (X v)=iterar 16 (3*X v) := by
  have a := ((exactos v (X v)).mpr (.inl rfl)).1
  have c := ((exactos v (3*X v)).mpr (.inr rfl)).1
  refine ⟨?_,a.trans c.symm⟩
  intro i t g
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le (show i≤15 by omega)
  obtain ⟨r,k⟩ := vertice v
  rw [e,sumar,g] at r
  rw [e,sumar] at k
  omega

theorem arbitrario (s : ℕ) :
    ∃ a, ∀ j i, i≤s → ∀ x,
      let v := a+2^s*j
      Gana 16 i (Y v) x ↔ x=X v ∨ x=3*X v := by
  obtain ⟨a,h⟩ := CodexBSubidaPar.resuelve
    (Nat.Coprime.pow 10 s (by decide : Nat.Coprime 3 2)) (by positivity) 7536
  refine ⟨a,?_⟩
  intro j i l x
  have z : 2^s∣Y (a+2^s*j)+1 := by
    rw [show Y (a+2^s*j)+1=7536+3^10*a+2^s*(3^10*j) by unfold Y;ring]
    exact Nat.dvd_add h (Nat.dvd_mul_right _ _)
  exact empate (dvd_trans (pow_dvd_pow 2 l) z)

end CodexBParPersistente

#print axioms CodexBParPersistente.empate
#print axioms CodexBParPersistente.vertice
#print axioms CodexBParPersistente.se_encuentran
#print axioms CodexBParPersistente.arbitrario

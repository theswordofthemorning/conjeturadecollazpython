import CodexBEmpateEnCero

/- Codex B · Con dos rectas que salen de x, el cociente de
   pasos detecta el retorno de T^d x y el peso. El caso 4/3
   caracteriza la entrada en {1,2} en el nivel binario exacto. -/
namespace CodexBFraccionCiclo
open Salidas Reinicios CodexBEntrada CodexBReduccionClasica CodexBPendientesImpares
attribute [local irreducible] T iterar peso
variable {x y a b d e H w k : ℕ}

def Doble (x : ℕ) := ∃ a b, 0<a ∧ 0<b ∧ a≠b ∧ Clasica x a x b
def Cuatro (x s : ℕ) := Clasica x (3*s) x (4*s)

theorem detecta (q : Odd k) (x d H w : ℕ) :
    Clasica x (2^d*(3^w*k)) x (2^(d+H)*k) ↔
    iterar H (iterar d x)=iterar d x ∧ peso H (iterar d x)=w := by
  rw [clasica (((by decide : Odd (3:ℕ)).pow (n:=w)).mul q) q,forma,forma,
    Prod.mk.injEq,sumar,Cota.sumaPeso,pow_add,mul_assoc]
  have t : 0<k := by have := Nat.odd_iff.mp q;omega
  constructor
  · rintro ⟨h,e⟩
    have r := Nat.eq_of_mul_eq_mul_left (by positivity : 0<3^peso d x) e
    exact ⟨h.symm,Nat.pow_right_injective (by decide : 2≤3)
      (Nat.eq_of_mul_eq_mul_right t r.symm)⟩
  rintro ⟨e,u⟩
  rw [e,u];exact ⟨rfl,rfl⟩

theorem dos (x : ℕ) : Doble x ↔ Repite x := by
  constructor
  · rintro ⟨a,b,p,q,h,g⟩
    obtain ⟨d,u,t,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
    obtain ⟨e,v,l,rfl⟩ := Nat.exists_eq_two_pow_mul_odd q.ne'
    rw [clasica t l,forma,forma,Prod.mk.injEq] at g
    by_contra r
    have w : d=e := fuga.mp r g.1
    subst e
    exact h (congrArg (2^d*·) (Nat.eq_of_mul_eq_mul_left (by positivity) g.2))
  rintro ⟨d,H,f⟩
  let w := peso (H+1) (iterar d x)
  have h := (detecta (by decide : Odd (1:ℕ)) x d (H+1) w).mpr ⟨f,rfl⟩
  rw [mul_one,mul_one] at h
  refine ⟨_,_,by positivity,by positivity,?_,h⟩
  simpa only [pow_zero,mul_one] using CodexBEmpateEnCero.diferentes d H w 0

theorem corto (y : ℕ) :
    (iterar 2 y=y ∧ peso 2 y=1) ↔ y=1 ∨ y=2 := by
  constructor
  · rintro ⟨e,l⟩
    rw [iterar,iterar,iterar] at e
    rw [peso,peso,peso] at l
    unfold T at e l
    split_ifs at e l <;> omega
  rintro (rfl|rfl) <;> decide +kernel

theorem cuatro (q : Odd k) (x d : ℕ) : Cuatro x (2^d*k) ↔
    iterar d x=1 ∨ iterar d x=2 := by
  rw [Cuatro,←corto,←detecta q]
  ring_nf

theorem uno (x : ℕ) :
    (∃ d, iterar d x=1) ↔ ∃ s, 0<s ∧ Cuatro x s := by
  constructor
  · rintro ⟨d,e⟩
    exact ⟨2^d*1,by positivity,(cuatro (by decide : Odd (1:ℕ)) _ _).mpr (.inl e)⟩
  rintro ⟨s,p,f⟩
  obtain ⟨d,k,q,rfl⟩ := Nat.exists_eq_two_pow_mul_odd p.ne'
  rcases (cuatro q x d).mp f with b|b
  · exact ⟨d,b⟩
  exact ⟨d+1,by rw [sumar,b];decide +kernel⟩

end CodexBFraccionCiclo
#print axioms CodexBFraccionCiclo.detecta
#print axioms CodexBFraccionCiclo.dos
#print axioms CodexBFraccionCiclo.corto
#print axioms CodexBFraccionCiclo.cuatro
#print axioms CodexBFraccionCiclo.uno


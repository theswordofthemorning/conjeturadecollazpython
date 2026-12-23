import CodexBListaRepetida

/- Codex B · El factor que queda después de tachar todos los
   bloques completos. Un bloque puede ser una potencia compuesta.
   No hace falta quitar los factores primos sobrantes. -/
namespace CodexBFactorDeVuelta
variable {A B x i j k s t d e : ℕ}

structure Factores (A B x i j d : ℕ) : Prop where
  pos : 0<d
  dos : ¬A∣d
  tres : ¬B∣d
  valor : x=A^i*B^j*d

theorem maximo (a : 1<A) (p : 0<x) :
    ∃ k, A^k∣x ∧ ¬A^(k+1)∣x := by
  let D := fun i=> A^i∣x
  let n := Nat.findGreatest D x
  have h : D n := Nat.findGreatest_spec (m:=0) (Nat.zero_le x) (by simp [D])
  refine ⟨n,h,?_⟩
  intro v
  have b := Nat.le_of_dvd p v
  have c : n+1<x := lt_of_lt_of_le Nat.lt_two_pow_self ((Nat.pow_le_pow_left a _).trans b)
  exact (Nat.not_succ_le_self n) (Nat.le_findGreatest (P:=D) c.le v)

theorem existe (a : 1<A) (b : 1<B) (q : A.Coprime B) (p : 0<x) :
    ∃ i j d, Factores A B x i j d := by
  obtain ⟨i,h,m⟩ := maximo a p
  obtain ⟨j,g,n⟩ := maximo b p
  obtain ⟨d,r⟩ := (q.pow i j).mul_dvd_of_dvd_of_dvd h g
  refine ⟨i,j,d,?_,?_,?_,r⟩
  · by_contra! f
    rw [show d=0 by omega,mul_zero] at r;omega
  · rintro ⟨u,l⟩
    exact m ⟨B^j*u,by rw [r,l,pow_succ];ring⟩
  rintro ⟨u,l⟩
  exact n ⟨A^i*u,by rw [r,l,pow_succ];ring⟩

theorem cambia (p : Factores A B x i j d) : Factores B A x j i d :=
  ⟨p.pos,p.tres,p.dos,by rw [p.valor,mul_comm (A^i)]⟩

theorem hasta (a : 0<A) (q : A.Coprime B) (p : Factores A B x i j d) :
    A^k∣x ↔ k ≤ i := by
  constructor
  · intro h
    by_contra! l
    have g := dvd_trans (Nat.pow_dvd_pow A (by omega : i+1≤k)) h
    rw [pow_succ,p.valor,mul_assoc] at g
    exact p.dos ((q.pow_right j).dvd_of_dvd_mul_left
      (Nat.dvd_of_mul_dvd_mul_left (by positivity : 0<A^i) g))
  intro b
  rw [p.valor]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.pow_dvd_pow _ b) _) _

theorem unico (a : 0<A) (b : 0<B) (q : A.Coprime B)
    (p : Factores A B x i j d) (m : Factores A B x s t e) :
    i=s ∧ j=t ∧ d=e := by
  have h : i=s := le_antisymm
    ((hasta a q m).mp ((hasta a q p).mpr le_rfl))
    ((hasta a q p).mp ((hasta a q m).mpr le_rfl))
  have g : j=t := le_antisymm
    ((hasta b q.symm (cambia m)).mp ((hasta b q.symm (cambia p)).mpr le_rfl))
    ((hasta b q.symm (cambia p)).mp ((hasta b q.symm (cambia m)).mpr le_rfl))
  subst s t
  exact ⟨rfl,rfl,Nat.eq_of_mul_eq_mul_left (by positivity : 0<A^i*B^j)
    (p.valor.symm.trans m.valor)⟩

end CodexBFactorDeVuelta
#print axioms CodexBFactorDeVuelta.existe
#print axioms CodexBFactorDeVuelta.hasta
#print axioms CodexBFactorDeVuelta.unico

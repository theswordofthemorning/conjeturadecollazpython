import CodexBCitaEnBloque

/- Codex B · Visita dirigida a una recta siempre par, en el reloj
   clásico. Una sola visita suficientemente lejana fuerza una
   fecha fija para todos los índices. La fecha es única. -/
namespace CodexBDireccionPar
open Salidas Reinicios IgualdadIdentitaria CodexBIdentidad CodexBDensidadGao
open CodexBSaldoRelativo CodexBPendientePorCita
attribute [local irreducible] T iterar peso camino
variable {x y a b d e i K k n m D : ℕ}

def Prueba (x a d y b e k : ℕ) :=
  ∃ i, 0 < i ∧ i+e=d ∧ iterar i x=y ∧ 3^peso i x*a=b ∧ i+peso i x=k+1

def Visita (x A y B : ℕ) := ∃ D, ∀ M, ∃ n≥M, ∃ k≤D, camino k (x+A*n)=y+B*n

theorem anterior (x i : ℕ) : camino (i+peso (i+1) x) x=2*iterar (i+1) x := by
  rw [CodexBImparesDistintos.peso_uno,CodexBVisita.paso,←add_assoc]
  by_cases h : iterar i x%2=0
  · rw [h,add_zero,CodexBUveReal.atajo,T,ite_eq_left h];omega
  rw [show iterar i x%2=1 by omega,camino_mas_uno,CodexBUveReal.atajo,
    paso_impar (by omega),T,ite_eq_right h];omega

theorem mitad (t : camino k x=2*y) :
    ∃ i, 0 < i ∧ iterar i x=y ∧ i+peso i x=k+1 := by
  rw [avance] at t
  have g := Hienas.suma_cuentas k x
  refine ⟨saldo 0 k x+1,by omega,?_,?_⟩
  · rw [CodexBEncuentroReloj.pasa,t,T,ite_eq_left (by omega)];omega
  rw [CodexBVueltaAtajo.cuenta,t,saldo];omega

theorem tramo (h : i+e=d) (x a n : ℕ) :
    iterar i (x+2^d*a*n)=iterar i x+2^e*(3^peso i x*a)*n ∧
    peso i (x+2^d*a*n)=peso i x := by
  rw [←h,pow_add,mul_assoc,mul_assoc,(alzar _ _ _).1,(alzar _ _ _).2]
  exact ⟨by ring,rfl⟩

theorem extrae (p : Odd a) (q : Odd b) (l : umbral x y (k+1)≤n)
    (t : camino k (x+2^d*a*n)=2*(y+2^e*b*n)) : Prueba x a d y b e k := by
  obtain ⟨i,f,g,z⟩ := mitad t
  have r : iterar i (x+2^d*a*n)=iterar 0 (y+2^e*b*n) := by rw [g,iterar]
  obtain ⟨u,v⟩ := descompone p q (by omega : i≤k+1) (Nat.zero_le _) l r
  have s : i+e=d := by omega
  have w := tramo s x a n
  have h := congrArg Prod.snd v
  change 3^peso i (x+2^d*a*n)*a=3^peso 0 (y+2^e*b*n)*b at h
  rw [w.2,peso,pow_zero,one_mul] at h
  rw [w.2] at z
  rw [w.1,h] at g
  exact ⟨i,f,s,Nat.add_right_cancel g,h,z⟩

theorem todas (g : Prueba x a d y b e k) (n : ℕ) :
    camino k (x+2^d*a*n)=2*(y+2^e*b*n) := by
  obtain ⟨i,p,s,u,v,t⟩ := g
  cases i with
  | zero => omega
  | succ i =>
    have w := tramo s x a n
    rw [show k=i+peso (i+1) (x+2^d*a*n) by rw [w.2];omega,anterior,w.1,u,v]

theorem unica (g : Prueba x a d y b e k) (h : Prueba x a d y b e m) : k=m := by
  obtain ⟨i,_,u,_,_,v⟩ := g
  obtain ⟨j,_,s,_,_,t⟩ := h
  rw [show i=j by omega] at v
  omega

theorem exacta (p : Odd a) (q : Odd b) :
    Visita x (2^d*a) (2*y) (2*(2^e*b)) ↔ ∃! k, Prueba x a d y b e k := by
  constructor
  · rintro ⟨D,h⟩
    obtain ⟨n,l,k,s,f⟩ := h (umbral x y (D+1))
    rw [mul_assoc 2,←mul_add] at f
    have t : umbral x y (k+1)≤n := (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide : 0<6) (Nat.succ_le_succ s))).trans l
    have v := extrae p q t f
    exact ⟨k,v,fun _ r=>unica r v⟩
  rintro ⟨k,g,_⟩
  exact ⟨k,fun m=>⟨m,le_rfl,k,le_rfl,by rw [todas g,mul_add,mul_assoc 2]⟩⟩

end CodexBDireccionPar
#print axioms CodexBDireccionPar.anterior
#print axioms CodexBDireccionPar.mitad
#print axioms CodexBDireccionPar.tramo
#print axioms CodexBDireccionPar.extrae
#print axioms CodexBDireccionPar.todas
#print axioms CodexBDireccionPar.unica
#print axioms CodexBDireccionPar.exacta


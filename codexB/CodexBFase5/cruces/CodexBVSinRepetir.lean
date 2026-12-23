import CodexBPasoVeintiocho
import CodexBRetorno5947

/- Codex B · A 111 enlaces del extremo, incluso la cima de un
   enlace queda por debajo del extremo. Una coincidencia más cerca
   daría un ciclo breve. De aquí la simplicidad del recorrido. -/
namespace CodexBVSinRepetir
open IgualdadIdentitaria CodexBPasoVeintiocho CodexBUltimoBrazo CodexBTramosAltos
open CodexBVertice CodexBPrimeraV
open CodexBCincoDescartes (Descarta descarta)
attribute [local irreducible] camino
variable {x y z v d m n i j k : ℕ}

structure Largo (d x y : ℕ) : Prop extends Via d x y where
  pos : 0<d
  gana : ∀ k, 52*k≤d → 6^k*V x≤5^k*V y
  lejos : ∀ i, i+5947≤d+1 → camino i x<V y

theorem uno (p : Corto d x y) : Largo d x y := by
  have l := p.largo
  refine ⟨p.toVia,l.1,?_,?_⟩
  · intro k g
    rw [show k=0 by omega,V,V,pow_zero,pow_zero,one_mul,one_mul]
    have := p.orden;omega
  intro i g;omega

theorem desde (p : Via d x y) (h : 0 < i) : camino (d+i) x=camino i y := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ i by omega)
  rw [←add_assoc,camino_suma,p.alto.1,camino_suma 1 j y,camino_mas_uno,camino,
    paso_impar p.impar,V]

theorem empalme (p : Via m x y) (q : Via n y z) (l : 0<n) : Via (m+n) x z := by
  refine ⟨p.orden.trans q.orden,q.impar,⟨?_,?_⟩,by rw [desde p l,q.brazo]⟩
  · rw [add_assoc,desde p (Nat.succ_pos _),q.alto.1]
  intro i hi u
  by_cases b : i≤m
  · exact p.alto.2 _ hi (by omega)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
  rw [desde p (by omega)]
  exact p.orden.trans (q.alto.2 _ (by omega) (by omega))

theorem cota (p : Largo n y z) (g : 52*111≤n) : 2^29*V y<V z := by
  have w := Nat.mul_lt_mul_of_pos_right
    (by decide +kernel : 5^111*2^29<6^111) (show 0<V y by rw [V];omega)
  rw [mul_assoc] at w
  exact Nat.lt_of_mul_lt_mul_left (w.trans_le (p.gana 111 g))

theorem antepone (p : Corto m x y) (q : Largo n y z) : Largo (m+n) x z := by
  have t := p.largo
  have l := q.pos
  refine ⟨empalme p.toVia q.toVia l,by omega,?_,?_⟩
  · rintro (_|k) g
    · rw [V,V,pow_zero,pow_zero,one_mul,one_mul]
      have := p.orden.trans q.orden;omega
    have e := q.gana k (by omega)
    rw [pow_succ 6,mul_assoc,pow_succ' 5,mul_assoc]
    apply (Nat.mul_le_mul_left _ p.gana).trans
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ e
  intro i g
  by_cases b : i≤m
  · exact (p.techo i (by omega)).trans_lt (cota q (by omega))
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show m ≤ i by omega)
  rw [desde p.toVia (by omega)]
  exact q.lejos _ (by omega)

theorem primera_vez (p : Largo d x y) (a : 0<x) (l : i≤d) : camino i x≠V y := by
  intro f
  have g : 4<V y := by have := p.orden;rw [V];omega
  by_cases b : i+5947≤d+1
  · exact (p.lejos i b).ne f
  apply CodexBRetorno5947.sin_retorno (k:=d+1-i) g (by omega) (by omega)
  rw [←f,←camino_suma,Nat.add_sub_of_le (by omega),p.alto.1,f]

theorem simple (p : Largo d x y) (a : 0<x) (b : i<j) (u : j≤d+1) :
    camino i x≠camino j x := by
  intro f
  have l := igual f (d+1-j)
  rw [Nat.add_sub_of_le u,p.alto.1] at l
  exact primera_vez p a (by omega : i+(d+1-j)≤d) l

theorem da (p : Largo d x y) (a : 0<x) :
    Par (V y) x y d 0 ∧ Descarta y x ∧ Alto x (V y) (d+1) ∧ Alto y (V y) 1 := by
  have b := p.impar
  have v : EsV (V y) := by rw [EsV,V];omega
  have m : Brazo (V y) (2*V y) x d :=
    ⟨p.brazo,by rw [paso_par (by omega)];omega,fun _ l=>primera_vez p a l⟩
  have q : Brazo (V y) (impar (V y)) y 0 := by
    refine ⟨by rw [camino,impar,V];omega,?_,?_⟩
    · rw [paso_impar (brazos v).1,←(brazos v).2.1]
    intro i hi
    rw [show i=0 by omega,camino,V];omega
  refine ⟨par v m q,descarta a p.orden ⟨1,d+1,(extremo q).trans p.alto.1.symm⟩,
    p.alto,extremo q,?_⟩
  intro i u h
  rw [show i=1 by omega,extremo q,V];omega

end CodexBVSinRepetir
#print axioms CodexBVSinRepetir.antepone
#print axioms CodexBVSinRepetir.primera_vez
#print axioms CodexBVSinRepetir.simple
#print axioms CodexBVSinRepetir.da

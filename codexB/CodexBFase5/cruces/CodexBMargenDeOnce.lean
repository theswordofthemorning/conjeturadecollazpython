import CodexBPrefijoDeOnce

/- Codex B · Orden exacto tras un prefijo. El mayor es el que
   procede por 33279 precisamente para los prefijos de peso mínimo,
   longitud a lo sumo cuatro y pareja de diferencia dos. -/
namespace CodexBMargenDeOnce
open Salidas (iterar T)
open Reinicios CodexBArranque CodexBNudoCorto CodexBUltimoBrazo CodexBDosExcepciones
open CodexBTextoDeUves CodexBFilasDeLectura CodexBSignoDeLasRamas
open CodexBPrefijoDeOnce CodexBSubfamiliasDelCruce CodexBPadresDelCruce
attribute [local irreducible] T iterar peso QuinceMenos.pendientes
variable {r t s x y z a b w n k : ℕ} {L : List Pieza}

theorem balance (j : total L+peso 16 t+17=peso 16 r+7+k) :
    factor (L++final t s) [.dos r s]<factor [.dos r s] (L++final t s) ↔
    3^k<2^(14*(largo L+1)) := by
  rw [factor,factor,(suma L _).1,(suma L _).2,peso3,show largo (final t s)=3 from rfl,
    show largo [.dos r s]=2 from rfl,show total [.dos r s]=peso 16 r+7 from rfl,
    ←add_assoc (total L),j,pow_add 3 (peso 16 r+7),show 14*(largo L+3)=28+14*(largo L+1) by omega,
    pow_add 2 28,←mul_assoc (2^28),mul_right_comm (2^28)]
  rw [Nat.mul_lt_mul_right (by positivity),Nat.mul_lt_mul_left (by positivity)]

theorem ruta (p : lee L x w) (q : Nudo t 33279 w b) (g : Cita 33279 s 14 b z) :
    lee (L++final t s) x z :=
  (concatena _ _ _ _).mpr ⟨_,p,b,q,z,g,rfl⟩

theorem compara (p : lee L x w) (i : largo L≤6) (q : Nudo t 33279 w b)
    (g : Cita 33279 s 14 b z) (f : Nudo r s a z) (h : s%9=0) :
    a<x ↔ Pareja t r ∧ largo L≤4 ∧ Debil L := by
  have e := CodexBDosLecturas.otra f g (by rw [CodexBCincoPuertas.puerta,ite_eq_left h])
    (by have := g.1.2;omega)
  obtain ⟨u,v,d⟩ := limite f.1 e q
  have m := coste p
  obtain ⟨a0,a1⟩ := CodexBFormaDelCruce.ida q g h f
  have t0 := (CodexBCincoPuertas.ancho q.1).1
  have l : largo (L++final t s)≤9 := by
    rw [(suma L _).1,show largo (final t s)=3 from rfl];omega
  have c := (simple (.dos r s) _ _).mpr f
  let k := total L+peso 16 t+17-(peso 16 r+7)
  have j : total L+peso 16 t+17=peso 16 r+7+k := by unfold k;omega
  rw [compara_ramas c (ruta p q g) (show 2≤9 by decide) l,balance j,frontera i (by omega)]
  rw [Pareja,Debil]
  exact ⟨fun ⟨l0,l1⟩=>⟨⟨q.1.1,f.1.1,a0,a1,by omega,by omega⟩,l0,by omega⟩,
    fun ⟨⟨_,_,_,_,l0,_⟩,l1,l2⟩=>⟨l1,by omega⟩⟩

theorem otro (p : lee L x w) (i : largo L≤6) (q : Nudo t 33279 w b)
    (g : Cita 33279 s 14 b z) (f : Nudo r s a z) (h : s%9=0) :
    x<a ↔ ¬(Pareja t r ∧ largo L≤4 ∧ Debil L) := by
  rw [←compara p i q g f h,not_lt]
  refine ⟨fun d=>d.le,fun d=>lt_of_le_of_ne d ?_⟩
  rintro rfl
  have e := igual_fecha (CodexBRutaAbierta.abre (ruta p q g)) (CodexBBitsDelCamino.ruta f)
  rw [(suma L _).1,show largo (final t s)=3 from rfl] at e
  omega

end CodexBMargenDeOnce
#print axioms CodexBMargenDeOnce.balance
#print axioms CodexBMargenDeOnce.ruta
#print axioms CodexBMargenDeOnce.compara
#print axioms CodexBMargenDeOnce.otro

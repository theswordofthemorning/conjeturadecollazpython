import CodexBCocienteDeUnaRuta

/- Codex B · Toda ruta finita del mapa es, sin excepciones, una
   sustitución de dos restos con el mismo parámetro natural. -/
namespace CodexBDosRestosYUnaRuta
open CodexBEncuentroDieciseis (viajero)
open CodexBUnaSalida (sigue punta)
open CodexBResiduoDeLaUve (M escala eleva)
open CodexBRelojDeMarcas (reloj)
open CodexBTramosDeUves (Trazo total realiza inicio relojes exacto)
open CodexBCongruenciaDeTramos (positiva espejo junta)
open CodexBCocienteDeUnaRuta (normal)
attribute [local irreducible] Salidas.T Salidas.iterar Reinicios.peso QuinceMenos.pendientes
variable {w x y d i j : ℕ}
set_option maxHeartbeats 1500000

noncomputable def entrada (w d : ℕ) := escala w*2^reloj w d
noncomputable def salida (w d : ℕ) := escala (sigue^[d] w)*3^total w d
noncomputable def menor (w d : ℕ) := w%entrada w d

theorem pos (w d : ℕ) : 0<entrada w d ∧ 0<salida w d :=
  ⟨Nat.mul_pos (positiva _) (by positivity),Nat.mul_pos (positiva _) (by positivity)⟩

theorem escalas (p : viajero w) (q : viajero x) (h : Trazo w x d) :
    entrada w d=entrada x d ∧ salida w d=salida x d := by
  have a := (CodexBDeUveAUve.datos p q (inicio h)).2.2.2.2
  have b := (CodexBDeUveAUve.datos (CodexBRedFuncional.mantiene p d).1
    (CodexBRedFuncional.mantiene q d).1 (h d le_rfl)).2.2.2.2
  rw [entrada,entrada,salida,salida,a,b,(relojes p q h).1,(relojes p q h).2]
  exact ⟨rfl,rfl⟩

theorem primero (p : viajero w) (d : ℕ) : viajero (menor w d) ∧ Trazo w (menor w d) d := by
  let k := M*2^reloj w d
  have g : punta w ≡ punta w%k [MOD M*2^reloj w d] := (Nat.mod_mod _ k).symm
  obtain ⟨x,⟨q,h,e⟩,_⟩ := CodexBBajarUnaUve.todos p g
  have l : x<entrada w d := by
    rw [(escalas p q h).1,←Nat.div_eq_zero_iff_lt (pos x d).1,entrada,←Nat.div_div_eq_div_mul]
    change CodexBCocienteDeUnaRuta.indice x/2^reloj x d=0
    rw [normal,e,←(relojes p q h).1,Nat.div_div_eq_div_mul]
    exact Nat.div_eq_of_lt (Nat.mod_lt _ (by unfold k M;positivity))
  have f : menor w d=x :=
    Nat.mod_eq_of_modEq ((CodexBCongruenciaDeTramos.vertices p q).mp h) l
  rw [f]
  exact ⟨q,h⟩

theorem regla (p : viajero w) (d i : ℕ) :
    viajero (menor w d+entrada w d*i) ∧ Trazo w (menor w d+entrada w d*i) d ∧
    sigue^[d] (menor w d+entrada w d*i)=sigue^[d] (menor w d)+salida w d*i := by
  obtain ⟨q,h⟩ := primero p d
  obtain ⟨r,s⟩ := escalas p q h
  have a : menor w d+entrada w d*i=eleva (menor w d) (2^reloj (menor w d) d*i) := by
    rw [r,entrada,eleva,mul_assoc]
  rw [a,(realiza q d i).2,s,salida,eleva,mul_assoc]
  exact ⟨CodexBResiduoDeLaUve.mantiene q _,junta h (realiza q d i).1,rfl⟩

theorem segundo (p : viajero w) (d : ℕ) :
    sigue^[d] (menor w d)=sigue^[d] w%salida w d := by
  have t := (regla p d (w/entrada w d)).2.2
  have a := CodexBCocienteDeUnaRuta.vertices p d
  change w/entrada w d=sigue^[d] w/salida w d at a
  rw [menor,Nat.mod_add_div,a] at t
  exact Nat.add_right_cancel (t.symm.trans (Nat.mod_add_div _ _).symm)

theorem completo (p : viajero w) :
    (viajero x ∧ Trazo w x d ∧ sigue^[d] x=y) ↔
      ∃ i, x=menor w d+entrada w d*i ∧ y=sigue^[d] w%salida w d+salida w d*i := by
  constructor
  · rintro ⟨q,h,rfl⟩
    have a := (CodexBCongruenciaDeTramos.vertices p q).mp h
    have e : x=menor w d+entrada w d*(x/entrada w d) := by
      rw [menor,show w%entrada w d=x%entrada w d from a,Nat.mod_add_div]
    have b := (regla p d (x/entrada w d)).2.2
    rw [←e,segundo p] at b
    exact ⟨_,e,b⟩
  rintro ⟨i,rfl,rfl⟩
  rw [←segundo p d]
  exact regla p d i

end CodexBDosRestosYUnaRuta
#print axioms CodexBDosRestosYUnaRuta.escalas
#print axioms CodexBDosRestosYUnaRuta.primero
#print axioms CodexBDosRestosYUnaRuta.regla
#print axioms CodexBDosRestosYUnaRuta.segundo
#print axioms CodexBDosRestosYUnaRuta.completo
